/*
 * This sidecar is the fixture's explicit libc client. It translates C stdio's
 * implementation-specific EOF convention into a stable Lace-facing sentinel,
 * and retains all stream inspection inside C. It calls no allocation API.
 */
#include <limits.h>
#include <stdio.h>

_Static_assert(CHAR_BIT == 8, "fixture requires eight-bit C bytes");
_Static_assert(UCHAR_MAX == 255, "fixture requires the byte range 0 through 255");
_Static_assert(sizeof(int) * CHAR_BIT == 32,
               "fixture requires the audited C int width");
_Static_assert(INT_MAX >= 256, "fixture requires an out-of-byte-range int sentinel");
_Static_assert(EOF < 0, "fixture requires EOF outside the unsigned-byte range");

enum {
    LACE_FIXTURE_END = 256,
    LACE_FIXTURE_INPUT_ERROR = 1,
    LACE_FIXTURE_OUTPUT_ERROR = 2,
    LACE_FIXTURE_FLUSH_ERROR = 3,
};

static int io_status = 0;

int lace_fixture_read_byte(void)
{
    int byte = getchar();
    if (byte != EOF) {
        return byte;
    }
    if (ferror(stdin) && io_status == 0) {
        io_status = LACE_FIXTURE_INPUT_ERROR;
    }
    return LACE_FIXTURE_END;
}

void lace_fixture_write_byte(int byte)
{
    if (byte < 0 || byte > UCHAR_MAX) {
        if (io_status == 0) {
            io_status = LACE_FIXTURE_OUTPUT_ERROR;
        }
        return;
    }
    if (putchar(byte) == EOF && io_status == 0) {
        io_status = LACE_FIXTURE_OUTPUT_ERROR;
    }
}

int lace_fixture_finish_io_status(void)
{
    if (fflush(stdout) == EOF && io_status == 0) {
        io_status = LACE_FIXTURE_FLUSH_ERROR;
    }
    return io_status;
}
