/*
 * Native providers for the literate buffered-echo application.
 *
 * The real build includes only the production shim, leaving its POSIX read and
 * write references for the explicitly later C-library input. Scripted builds
 * replace those two host operations beneath the same shim. Each request is
 * checked before progress is reported; a mismatch exits immediately with a
 * status outside the Lace program's contract. `writev` publishes precisely the
 * prefix that the scripted write claims, so exact captured stdout remains
 * honest evidence rather than an invented provider result.
 *
 * `LACE_ECHO_SHORT_SUCCESS` interrupts both directions and completes several
 * short transfers. `LACE_ECHO_READ_ERROR` writes `xy`, then interrupts and
 * fails the following read. `LACE_ECHO_WRITE_ZERO` completes `ABCD`, writes two
 * bytes of the next chunk, then reports zero. `LACE_ECHO_WRITE_SYSTEM` likewise
 * completes `ABCD`, writes one byte, interrupts once, and reports EPIPE.
 */
#include "../../../../stdlib/posix-provider.c"

#if !defined(LACE_FIXTURE_REAL)

#include <stdlib.h>
#include <sys/uio.h>

#if (defined(LACE_ECHO_SHORT_SUCCESS) + defined(LACE_ECHO_READ_ERROR) \
    + defined(LACE_ECHO_WRITE_ZERO) + defined(LACE_ECHO_WRITE_SYSTEM)) != 1
#error "select exactly one buffered-echo deterministic scenario"
#endif

static int read_call_count;
static int write_call_count;

static void fail_fixture(void)
{
    _Exit(90);
}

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

static void publish_prefix(void const *source, size_t count)
{
    struct iovec region;
    ssize_t published;
    region.iov_base = (void *)source;
    region.iov_len = count;
    published = writev(1, &region, 1);
    if (published < 0 || (size_t)published != count) {
        _Exit(91);
    }
}

static ssize_t publish_and_report(void const *source, size_t count)
{
    publish_prefix(source, count);
    return (ssize_t)count;
}

ssize_t read(int descriptor, void *destination, size_t count)
{
    unsigned char *bytes = destination;
    ++read_call_count;
    if (descriptor != 0 || count != 4) {
        fail_fixture();
    }

#if defined(LACE_ECHO_SHORT_SUCCESS)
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
        return 0;
    }
#elif defined(LACE_ECHO_READ_ERROR)
    if (read_call_count == 1) {
        bytes[0] = 'x';
        bytes[1] = 'y';
        return 2;
    }
    if (read_call_count == 2) {
        errno = EINTR;
        return -1;
    }
    if (read_call_count == 3) {
        errno = EIO;
        return -1;
    }
#elif defined(LACE_ECHO_WRITE_ZERO)
    if (read_call_count == 1) {
        bytes[0] = 'A';
        bytes[1] = 'B';
        bytes[2] = 'C';
        bytes[3] = 'D';
        return 4;
    }
    if (read_call_count == 2) {
        bytes[0] = 'W';
        bytes[1] = 'X';
        bytes[2] = 'Y';
        bytes[3] = 'Z';
        return 4;
    }
#elif defined(LACE_ECHO_WRITE_SYSTEM)
    if (read_call_count == 1) {
        bytes[0] = 'A';
        bytes[1] = 'B';
        bytes[2] = 'C';
        bytes[3] = 'D';
        return 4;
    }
    if (read_call_count == 2) {
        bytes[0] = 'Q';
        bytes[1] = 'R';
        bytes[2] = 'S';
        bytes[3] = 'T';
        return 4;
    }
#endif

    fail_fixture();
    return -1;
}

ssize_t write(int descriptor, void const *source, size_t count)
{
#if defined(LACE_ECHO_SHORT_SUCCESS)
    static unsigned char const scenario1_first[] = {'A', 0, 'B'};
    static unsigned char const scenario1_first_tail[] = {0, 'B'};
    static unsigned char const scenario1_second[] = {'C'};
#elif defined(LACE_ECHO_READ_ERROR)
    static unsigned char const scenario2_first[] = {'x', 'y'};
#elif defined(LACE_ECHO_WRITE_ZERO)
    static unsigned char const earlier_chunk[] = {'A', 'B', 'C', 'D'};
    static unsigned char const scenario3_first[] = {'W', 'X', 'Y', 'Z'};
    static unsigned char const scenario3_tail[] = {'Y', 'Z'};
#elif defined(LACE_ECHO_WRITE_SYSTEM)
    static unsigned char const earlier_chunk[] = {'A', 'B', 'C', 'D'};
    static unsigned char const scenario4_first[] = {'Q', 'R', 'S', 'T'};
    static unsigned char const scenario4_tail[] = {'R', 'S', 'T'};
#endif
    ++write_call_count;
    if (descriptor != 1) {
        fail_fixture();
    }

#if defined(LACE_ECHO_SHORT_SUCCESS)
    if (write_call_count == 1
        && bytes_equal(source, count, scenario1_first, sizeof scenario1_first)) {
        errno = EINTR;
        return -1;
    }
    if (write_call_count == 2
        && bytes_equal(source, count, scenario1_first, sizeof scenario1_first)) {
        return publish_and_report(source, 1);
    }
    if (write_call_count == 3
        && bytes_equal(
            source,
            count,
            scenario1_first_tail,
            sizeof scenario1_first_tail)) {
        return publish_and_report(source, 2);
    }
    if (write_call_count == 4
        && bytes_equal(source, count, scenario1_second, sizeof scenario1_second)) {
        errno = EINTR;
        return -1;
    }
    if (write_call_count == 5
        && bytes_equal(source, count, scenario1_second, sizeof scenario1_second)) {
        return publish_and_report(source, 1);
    }
#elif defined(LACE_ECHO_READ_ERROR)
    if (write_call_count == 1
        && bytes_equal(source, count, scenario2_first, sizeof scenario2_first)) {
        return publish_and_report(source, 2);
    }
#elif defined(LACE_ECHO_WRITE_ZERO)
    if (write_call_count == 1
        && bytes_equal(source, count, earlier_chunk, sizeof earlier_chunk)) {
        return publish_and_report(source, 4);
    }
    if (write_call_count == 2
        && bytes_equal(source, count, scenario3_first, sizeof scenario3_first)) {
        return publish_and_report(source, 2);
    }
    if (write_call_count == 3
        && bytes_equal(source, count, scenario3_tail, sizeof scenario3_tail)) {
        return 0;
    }
#elif defined(LACE_ECHO_WRITE_SYSTEM)
    if (write_call_count == 1
        && bytes_equal(source, count, earlier_chunk, sizeof earlier_chunk)) {
        return publish_and_report(source, 4);
    }
    if (write_call_count == 2
        && bytes_equal(source, count, scenario4_first, sizeof scenario4_first)) {
        return publish_and_report(source, 1);
    }
    if (write_call_count == 3
        && bytes_equal(source, count, scenario4_tail, sizeof scenario4_tail)) {
        errno = EINTR;
        return -1;
    }
    if (write_call_count == 4
        && bytes_equal(source, count, scenario4_tail, sizeof scenario4_tail)) {
        errno = EPIPE;
        return -1;
    }
#endif

    fail_fixture();
    return -1;
}

#endif
