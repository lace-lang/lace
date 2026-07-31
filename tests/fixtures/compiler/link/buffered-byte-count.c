/*
 * Real and deterministic providers for the buffered byte-count program.
 *
 * Deterministic reads make chunk boundaries observable without changing the
 * public Lace application. Scripted writes validate the exact decimal region
 * and use `writev` to publish only progress they report. Any unexpected
 * descriptor, region, byte, or call order exits outside the application's
 * status vocabulary.
 *
 * `LACE_COUNT_SHORT_SUCCESS` interrupts input, returns 3/1/2-byte chunks,
 * interrupts output, and publishes `6\n` in two writes. `LACE_COUNT_READ_ERROR`
 * returns three bytes, then interrupts and fails before any count is written.
 */
#include "../../../../stdlib/posix-provider.c"

#if !defined(LACE_FIXTURE_REAL)

#include <stdlib.h>
#include <sys/uio.h>

#if (defined(LACE_COUNT_SHORT_SUCCESS) + defined(LACE_COUNT_READ_ERROR)) != 1
#error "select exactly one buffered-byte-count deterministic scenario"
#endif

static int read_call_count;
static int write_call_count;

static void fail_fixture(void)
{
    _Exit(90);
}

#if defined(LACE_COUNT_SHORT_SUCCESS)

static int bytes_equal(
    void const *actual,
    size_t actual_count,
    unsigned char const *expected,
    size_t expected_count)
{
    unsigned char const *actual_bytes = actual;
    size_t index = 0;
    if (actual_count != expected_count) {
        return 0;
    }
    while (index < actual_count) {
        if (actual_bytes[index] != expected[index]) {
            return 0;
        }
        ++index;
    }
    return 1;
}

static ssize_t publish_and_report(void const *source, size_t count)
{
    struct iovec region;
    ssize_t published;
    region.iov_base = (void *)source;
    region.iov_len = count;
    published = writev(1, &region, 1);
    if (published < 0 || (size_t)published != count) {
        _Exit(91);
    }
    return (ssize_t)count;
}

#endif

ssize_t read(int descriptor, void *destination, size_t count)
{
    unsigned char *bytes = destination;
    ++read_call_count;
    if (descriptor != 0 || count != 4) {
        fail_fixture();
    }

#if defined(LACE_COUNT_SHORT_SUCCESS)
    if (read_call_count == 1) {
        errno = EINTR;
        return -1;
    }
    if (read_call_count == 2) {
        bytes[0] = 'A';
        bytes[1] = 0;
        bytes[2] = 'B';
        return 3;
    }
    if (read_call_count == 3) {
        bytes[0] = 'C';
        return 1;
    }
    if (read_call_count == 4) {
        bytes[0] = 'D';
        bytes[1] = '\n';
        return 2;
    }
    if (read_call_count == 5) {
        return 0;
    }
#elif defined(LACE_COUNT_READ_ERROR)
    if (read_call_count == 1) {
        bytes[0] = 'x';
        bytes[1] = 'y';
        bytes[2] = 'z';
        return 3;
    }
    if (read_call_count == 2) {
        errno = EINTR;
        return -1;
    }
    if (read_call_count == 3) {
        errno = EIO;
        return -1;
    }
#endif

    fail_fixture();
    return -1;
}

ssize_t write(int descriptor, void const *source, size_t count)
{
#if defined(LACE_COUNT_SHORT_SUCCESS)
    static unsigned char const complete[] = {'6', '\n'};
    static unsigned char const tail[] = {'\n'};
    ++write_call_count;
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
        return publish_and_report(source, 1);
    }
    if (write_call_count == 3
        && bytes_equal(source, count, tail, sizeof tail)) {
        return publish_and_report(source, 1);
    }
#elif defined(LACE_COUNT_READ_ERROR)
    (void)descriptor;
    (void)source;
    (void)count;
    ++write_call_count;
#endif

    fail_fixture();
    return -1;
}

#endif
