/*
 * Scripted providers for the canonical fixed-capacity RPN application.
 *
 * Exactly one scenario is selected for each native build. Read-only scenarios
 * leave host write intact so the fixture can assert the application's exact
 * diagnostic. Write scenarios leave host read intact and inspect every byte
 * window passed to the provider.
 *
 * The exact-capacity pair proves the separate one-byte overflow probe. The
 * short-success path interrupts both directions and checks every rebased
 * suffix. The remaining paths force a read error after a prefix, zero progress
 * and EPIPE after stdout prefixes, and failure while writing an ordinary
 * stderr diagnostic. Any recursive diagnostic attempt reaches an unexpected
 * call and aborts outside the application's status contract. Positive scripted
 * progress is published through `writev`, which this sidecar does not replace,
 * so captured stream prefixes remain exact evidence of provider side effects.
 */
#include "../../../../stdlib/posix-provider.c"

#include <stdlib.h>
#include <string.h>
#include <sys/uio.h>

#if (defined(RPN_EXACT_CAPACITY) + defined(RPN_INPUT_TOO_LONG) \
    + defined(RPN_SHORT_SUCCESS) + defined(RPN_READ_ERROR) \
    + defined(RPN_WRITE_ZERO) + defined(RPN_WRITE_SYSTEM) \
    + defined(RPN_DIAGNOSTIC_WRITE_ERROR)) != 1
#error "select exactly one fixed-capacity RPN scenario"
#endif

static void fail_fixture(void)
{
    _Exit(90);
}

#if defined(RPN_EXACT_CAPACITY) || defined(RPN_INPUT_TOO_LONG) \
    || defined(RPN_SHORT_SUCCESS) || defined(RPN_READ_ERROR)

static int read_call_count;

ssize_t read(int descriptor, void *destination, size_t count)
{
    unsigned char *bytes = destination;
    ++read_call_count;
    if (descriptor != 0) {
        fail_fixture();
    }

#if defined(RPN_EXACT_CAPACITY) || defined(RPN_INPUT_TOO_LONG)
    if (read_call_count == 1 && count == 256) {
        memset(bytes, ' ', count);
        bytes[0] = '2';
        bytes[1] = ' ';
        bytes[2] = '3';
        bytes[3] = ' ';
        bytes[4] = '+';
        return 256;
    }
    if (read_call_count == 2 && count == 1) {
#if defined(RPN_EXACT_CAPACITY)
        return 0;
#else
        bytes[0] = 'X';
        return 1;
#endif
    }
#elif defined(RPN_SHORT_SUCCESS)
    if (read_call_count == 1 && count == 256) {
        errno = EINTR;
        return -1;
    }
    if (read_call_count == 2 && count == 256) {
        memcpy(bytes, "20 3", 4);
        return 4;
    }
    if (read_call_count == 3 && count == 252) {
        memcpy(bytes, " - 4 *", 6);
        return 6;
    }
    if (read_call_count == 4 && count == 246) {
        return 0;
    }
#elif defined(RPN_READ_ERROR)
    if (read_call_count == 1 && count == 256) {
        memcpy(bytes, "2 ", 2);
        return 2;
    }
    if (read_call_count == 2 && count == 254) {
        errno = EINTR;
        return -1;
    }
    if (read_call_count == 3 && count == 254) {
        errno = EIO;
        return -1;
    }
#endif

    fail_fixture();
    return -1;
}

#endif

#if defined(RPN_SHORT_SUCCESS) || defined(RPN_WRITE_ZERO) \
    || defined(RPN_WRITE_SYSTEM) || defined(RPN_DIAGNOSTIC_WRITE_ERROR)

static int write_call_count;

static int bytes_equal(
    void const *actual,
    size_t actual_count,
    unsigned char const *expected,
    size_t expected_count)
{
    return actual_count == expected_count
        && memcmp(actual, expected, expected_count) == 0;
}

static ssize_t publish_and_report(
    int descriptor,
    void const *source,
    size_t count)
{
    struct iovec region;
    ssize_t published;
    region.iov_base = (void *)source;
    region.iov_len = count;
    published = writev(descriptor, &region, 1);
    if (published < 0 || (size_t)published != count) {
        _Exit(91);
    }
    return published;
}

ssize_t write(int descriptor, void const *source, size_t count)
{
    ++write_call_count;

#if defined(RPN_SHORT_SUCCESS)
    {
        static unsigned char const complete[] = {'6', '8', '\n'};
        static unsigned char const after_one[] = {'8', '\n'};
        static unsigned char const final[] = {'\n'};
        if (descriptor != 1) {
            fail_fixture();
        }
        if (write_call_count == 1
            && bytes_equal(source, count, complete, sizeof complete)) {
            errno = EINTR;
            return -1;
        }
        if (write_call_count == 2
            && bytes_equal(source, count, complete, sizeof complete)) {
            return publish_and_report(descriptor, source, 1);
        }
        if (write_call_count == 3
            && bytes_equal(source, count, after_one, sizeof after_one)) {
            return publish_and_report(descriptor, source, 1);
        }
        if (write_call_count == 4
            && bytes_equal(source, count, final, sizeof final)) {
            return publish_and_report(descriptor, source, 1);
        }
    }
#elif defined(RPN_WRITE_ZERO)
    {
        static unsigned char const result[] = {'5', '\n'};
        static unsigned char const result_tail[] = {'\n'};
        static unsigned char const diagnostic[] =
            "error: output write made no progress\n";
        if (write_call_count == 1 && descriptor == 1
            && bytes_equal(source, count, result, sizeof result)) {
            return publish_and_report(descriptor, source, 1);
        }
        if (write_call_count == 2 && descriptor == 1
            && bytes_equal(
                source,
                count,
                result_tail,
                sizeof result_tail)) {
            return 0;
        }
        if (write_call_count == 3 && descriptor == 2
            && bytes_equal(
                source,
                count,
                diagnostic,
                sizeof diagnostic - 1)) {
            return publish_and_report(descriptor, source, count);
        }
    }
#elif defined(RPN_WRITE_SYSTEM)
    {
        static unsigned char const result[] = {'6', '8', '\n'};
        static unsigned char const result_tail[] = {'8', '\n'};
        static unsigned char const diagnostic[] =
            "error: output write failed\n";
        if (write_call_count == 1 && descriptor == 1
            && bytes_equal(source, count, result, sizeof result)) {
            return publish_and_report(descriptor, source, 1);
        }
        if (write_call_count == 2 && descriptor == 1
            && bytes_equal(
                source,
                count,
                result_tail,
                sizeof result_tail)) {
            errno = EINTR;
            return -1;
        }
        if (write_call_count == 3 && descriptor == 1
            && bytes_equal(
                source,
                count,
                result_tail,
                sizeof result_tail)) {
            errno = EPIPE;
            return -1;
        }
        if (write_call_count == 4 && descriptor == 2
            && bytes_equal(
                source,
                count,
                diagnostic,
                sizeof diagnostic - 1)) {
            return publish_and_report(descriptor, source, count);
        }
    }
#elif defined(RPN_DIAGNOSTIC_WRITE_ERROR)
    {
        static unsigned char const diagnostic[] =
            "error: stack underflow\n";
        if (write_call_count == 1 && descriptor == 2
            && bytes_equal(
                source,
                count,
                diagnostic,
                sizeof diagnostic - 1)) {
            return publish_and_report(descriptor, source, 3);
        }
        if (write_call_count == 2 && descriptor == 2
            && bytes_equal(
                source,
                count,
                diagnostic + 3,
                sizeof diagnostic - 4)) {
            errno = EIO;
            return -1;
        }
    }
#endif

    fail_fixture();
    return -1;
}

#endif
