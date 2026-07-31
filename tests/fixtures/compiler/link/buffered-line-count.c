/*
 * Real and deterministic providers for the buffered line-feed counter.
 *
 * The deterministic source bytes make the exact line definition observable:
 * only byte 10 contributes, while NUL and ordinary bytes cross chunk
 * boundaries unchanged. The scripted output path validates and publishes the
 * decimal active prefix through `writev`, independently of the overridden
 * POSIX `write` consumed by the production Lace shim.
 *
 * `LACE_LINE_COUNT_SHORT_SUCCESS` interrupts input, returns chunks containing
 * exactly three line feeds, then interrupts and splits the `3\n` output.
 * `LACE_LINE_COUNT_READ_ERROR` returns one counted line feed before a later
 * interrupted read ends in EIO; that collection failure must write nothing.
 */
#include "../../../../stdlib/posix-provider.c"

#if !defined(LACE_FIXTURE_REAL)

#include <stdlib.h>
#include <sys/uio.h>

#if (defined(LACE_LINE_COUNT_SHORT_SUCCESS) \
    + defined(LACE_LINE_COUNT_READ_ERROR)) != 1
#error "select exactly one buffered-line-count deterministic scenario"
#endif

static int read_call_count;
static int write_call_count;

static void fail_fixture(void)
{
    _Exit(90);
}

#if defined(LACE_LINE_COUNT_SHORT_SUCCESS)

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

#if defined(LACE_LINE_COUNT_SHORT_SUCCESS)
    if (read_call_count == 1) {
        errno = EINTR;
        return -1;
    }
    if (read_call_count == 2) {
        bytes[0] = '\n';
        bytes[1] = 0;
        bytes[2] = 'A';
        bytes[3] = '\n';
        return 4;
    }
    if (read_call_count == 3) {
        bytes[0] = 'B';
        bytes[1] = '\n';
        return 2;
    }
    if (read_call_count == 4) {
        return 0;
    }
#elif defined(LACE_LINE_COUNT_READ_ERROR)
    if (read_call_count == 1) {
        bytes[0] = 'A';
        bytes[1] = '\n';
        bytes[2] = 'B';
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
#if defined(LACE_LINE_COUNT_SHORT_SUCCESS)
    static unsigned char const complete[] = {'3', '\n'};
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
#elif defined(LACE_LINE_COUNT_READ_ERROR)
    (void)descriptor;
    (void)source;
    (void)count;
    ++write_call_count;
#endif

    fail_fixture();
    return -1;
}

#endif
