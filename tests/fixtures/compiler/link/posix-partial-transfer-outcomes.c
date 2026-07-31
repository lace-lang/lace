/*
 * Deterministic partial-transfer scripts beneath the production POSIX shim.
 *
 * Including the repository provider preserves its exact errno snapshot and
 * scalar encoding boundary. Descriptor-specific states then prove that the
 * strong Lace wrappers retry only interruption, stop reads after their first
 * positive result, advance writes by confirmed progress, and never invoke a
 * provider for a valid empty selection. The exported errno helpers replace
 * ambient errno before Lace compares a returned failure code, demonstrating
 * that the provider snapshot—not later process state—owns that typed result.
 */
#include "../../../../stdlib/posix-provider.c"

enum {
    READ_EMPTY = 100,
    READ_FIRST = 101,
    READ_RETRY = 102,
    READ_END = 103,
    READ_ERROR_AFTER_INTERRUPT = 104,
    WRITE_ARRAY_EMPTY = 200,
    WRITE_STRING_EMPTY = 201,
    WRITE_ARRAY_COMPLETE = 202,
    WRITE_ZERO_INITIAL = 203,
    WRITE_ZERO_AFTER_PROGRESS = 204,
    WRITE_STRING_ERROR = 205,
};

static int fixture_failed;
static int read_empty_calls;
static int read_first_calls;
static int read_retry_calls;
static int read_end_calls;
static int read_error_calls;
static int write_array_empty_calls;
static int write_string_empty_calls;
static int write_complete_calls;
static int write_zero_initial_calls;
static int write_zero_after_calls;
static int write_string_error_calls;

static void fill_bytes(void *destination, size_t count, unsigned char first)
{
    unsigned char *bytes = destination;
    size_t index = 0;
    while (index < count) {
        bytes[index] = (unsigned char)(first + index);
        ++index;
    }
}

ssize_t read(int descriptor, void *destination, size_t count)
{
    switch (descriptor) {
    case READ_EMPTY:
        ++read_empty_calls;
        return 0;
    case READ_FIRST:
        ++read_first_calls;
        if (read_first_calls != 1 || count != 4) {
            fixture_failed = 1;
        }
        fill_bytes(destination, count, 101);
        return 1;
    case READ_RETRY:
        ++read_retry_calls;
        if (count != 4 || read_retry_calls > 2) {
            fixture_failed = 1;
        }
        if (read_retry_calls == 1) {
            fill_bytes(destination, count, 111);
            errno = EINTR;
            return -1;
        }
        fill_bytes(destination, count, 121);
        return 2;
    case READ_END:
        ++read_end_calls;
        if (read_end_calls != 1 || count != 3) {
            fixture_failed = 1;
        }
        fill_bytes(destination, count, 131);
        return 0;
    case READ_ERROR_AFTER_INTERRUPT:
        ++read_error_calls;
        if (count != 2 || read_error_calls > 2) {
            fixture_failed = 1;
        }
        fill_bytes(destination, count, 141);
        errno = read_error_calls == 1 ? EINTR : EIO;
        return -1;
    default:
        fixture_failed = 1;
        errno = EINVAL;
        return -1;
    }
}

static int bytes_equal(
    void const *source,
    size_t count,
    unsigned char const *expected,
    size_t expected_count)
{
    unsigned char const *bytes = source;
    size_t index = 0;
    if (count != expected_count) {
        return 0;
    }
    while (index < count) {
        if (bytes[index] != expected[index]) {
            return 0;
        }
        ++index;
    }
    return 1;
}

ssize_t write(int descriptor, void const *source, size_t count)
{
    static unsigned char const complete0[] = {20, 30, 40, 50};
    static unsigned char const complete1[] = {30, 40, 50};
    static unsigned char const complete2[] = {50};
    static unsigned char const zero_initial[] = {10, 20};
    static unsigned char const zero_after0[] = {20, 30, 40, 50};
    static unsigned char const zero_after1[] = {40, 50};
    static unsigned char const string0[] = {'B', 'C', 'D'};
    static unsigned char const string1[] = {'C', 'D'};

    switch (descriptor) {
    case WRITE_ARRAY_EMPTY:
        ++write_array_empty_calls;
        return 0;
    case WRITE_STRING_EMPTY:
        ++write_string_empty_calls;
        return 0;
    case WRITE_ARRAY_COMPLETE:
        ++write_complete_calls;
        if (write_complete_calls == 1) {
            if (!bytes_equal(source, count, complete0, sizeof complete0)) {
                fixture_failed = 1;
            }
            errno = EINTR;
            return -1;
        }
        if (write_complete_calls == 2) {
            if (!bytes_equal(source, count, complete0, sizeof complete0)) {
                fixture_failed = 1;
            }
            return 1;
        }
        if (write_complete_calls == 3) {
            if (!bytes_equal(source, count, complete1, sizeof complete1)) {
                fixture_failed = 1;
            }
            return 2;
        }
        if (write_complete_calls == 4) {
            if (!bytes_equal(source, count, complete2, sizeof complete2)) {
                fixture_failed = 1;
            }
            return 1;
        }
        fixture_failed = 1;
        return 0;
    case WRITE_ZERO_INITIAL:
        ++write_zero_initial_calls;
        if (!bytes_equal(source, count, zero_initial, sizeof zero_initial)) {
            fixture_failed = 1;
        }
        return 0;
    case WRITE_ZERO_AFTER_PROGRESS:
        ++write_zero_after_calls;
        if (write_zero_after_calls == 1) {
            if (!bytes_equal(source, count, zero_after0, sizeof zero_after0)) {
                fixture_failed = 1;
            }
            return 2;
        }
        if (write_zero_after_calls == 2) {
            if (!bytes_equal(source, count, zero_after1, sizeof zero_after1)) {
                fixture_failed = 1;
            }
            return 0;
        }
        fixture_failed = 1;
        return 0;
    case WRITE_STRING_ERROR:
        ++write_string_error_calls;
        if (write_string_error_calls == 1) {
            if (!bytes_equal(source, count, string0, sizeof string0)) {
                fixture_failed = 1;
            }
            return 1;
        }
        if (!bytes_equal(source, count, string1, sizeof string1)) {
            fixture_failed = 1;
        }
        if (write_string_error_calls == 2) {
            errno = EINTR;
            return -1;
        }
        if (write_string_error_calls == 3) {
            errno = EPIPE;
            return -1;
        }
        fixture_failed = 1;
        return 0;
    default:
        fixture_failed = 1;
        errno = EINVAL;
        return -1;
    }
}

int lace_fixture_clobber_errno_and_get_eio(void)
{
    errno = EINVAL;
    return EIO;
}

int lace_fixture_clobber_errno_and_get_epipe(void)
{
    errno = EINVAL;
    return EPIPE;
}

int lace_fixture_provider_status(void)
{
    return fixture_failed
        || read_empty_calls != 0
        || read_first_calls != 1
        || read_retry_calls != 2
        || read_end_calls != 1
        || read_error_calls != 2
        || write_array_empty_calls != 0
        || write_string_empty_calls != 0
        || write_complete_calls != 4
        || write_zero_initial_calls != 1
        || write_zero_after_calls != 2
        || write_string_error_calls != 3;
}
