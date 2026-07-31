/*
 * Deterministic POSIX primitive beneath the repository-owned provider shim.
 *
 * Including the production source makes this object exercise the exact errno
 * snapshot and encoding implementation that a hosted artifact would compile.
 * The local `read` and `write` definitions replace the nondeterministic OS
 * operations with descriptor-selected outcomes, deliberately writing the
 * complete read scratch extent even when the reported progress is shorter or
 * absent. The Lace wrapper must publish only authenticated progress.
 */
#include "../../../../stdlib/posix-provider.c"

enum {
    READ_PARTIAL = 101,
    READ_END = 102,
    READ_INTERRUPTED = 103,
    READ_ERROR = 104,
    READ_EMPTY = 105,
    WRITE_PARTIAL = 201,
    WRITE_ZERO = 202,
    WRITE_INTERRUPTED = 203,
    WRITE_ERROR = 204,
    WRITE_STRING = 205,
    WRITE_EMPTY = 206,
};

static int fixture_failed;
static int read_partial_calls;
static int read_end_calls;
static int read_interrupted_calls;
static int read_error_calls;
static int read_empty_calls;
static int write_partial_calls;
static int write_zero_calls;
static int write_interrupted_calls;
static int write_error_calls;
static int write_string_calls;
static int write_empty_calls;

static void fill_read_extent(void *destination, size_t count)
{
    unsigned char *bytes = destination;
    size_t index = 0;
    while (index < count) {
        bytes[index] = (unsigned char)(101u + index);
        ++index;
    }
}

ssize_t read(int descriptor, void *destination, size_t count)
{
    switch (descriptor) {
    case READ_PARTIAL:
        ++read_partial_calls;
        if (count != 4) {
            fixture_failed = 1;
        }
        fill_read_extent(destination, count);
        return 2;
    case READ_END:
        ++read_end_calls;
        fill_read_extent(destination, count);
        return 0;
    case READ_INTERRUPTED:
        ++read_interrupted_calls;
        fill_read_extent(destination, count);
        errno = EINTR;
        return -1;
    case READ_ERROR:
        ++read_error_calls;
        fill_read_extent(destination, count);
        errno = EIO;
        return -1;
    case READ_EMPTY:
        ++read_empty_calls;
        if (count != 0) {
            fixture_failed = 1;
        }
        return 0;
    default:
        fixture_failed = 1;
        errno = EINVAL;
        return -1;
    }
}

static int bytes_equal(
    void const *source,
    size_t count,
    unsigned char first,
    unsigned char second)
{
    unsigned char const *bytes = source;
    return count == 2 && bytes[0] == first && bytes[1] == second;
}

ssize_t write(int descriptor, void const *source, size_t count)
{
    switch (descriptor) {
    case WRITE_PARTIAL:
        ++write_partial_calls;
        if (!bytes_equal(source, count, 2, 3)) {
            fixture_failed = 1;
        }
        return 1;
    case WRITE_ZERO:
        ++write_zero_calls;
        return 0;
    case WRITE_INTERRUPTED:
        ++write_interrupted_calls;
        errno = EINTR;
        return -1;
    case WRITE_ERROR:
        ++write_error_calls;
        errno = EIO;
        return -1;
    case WRITE_STRING:
        ++write_string_calls;
        if (!bytes_equal(source, count, 97, 99)) {
            fixture_failed = 1;
        }
        return 2;
    case WRITE_EMPTY:
        ++write_empty_calls;
        if (count != 0) {
            fixture_failed = 1;
        }
        return 0;
    default:
        fixture_failed = 1;
        errno = EINVAL;
        return -1;
    }
}

int lace_fixture_eio(void)
{
    return EIO;
}

int lace_fixture_provider_status(void)
{
    return fixture_failed
        || read_partial_calls != 1
        || read_end_calls != 1
        || read_interrupted_calls != 1
        || read_error_calls != 1
        || read_empty_calls != 1
        || write_partial_calls != 1
        || write_zero_calls != 1
        || write_interrupted_calls != 1
        || write_error_calls != 1
        || write_string_calls != 1
        || write_empty_calls != 1;
}
