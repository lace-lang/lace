/*
 * This sidecar is deliberately self-contained: it uses target C/POSIX scalar
 * types but calls no library API. The Lace build must receive this object as an
 * explicit native input; recognizing the C calling convention cannot provide
 * its definitions or add a libc dependency.
 */
#include <limits.h>
#include <stddef.h>
#include <sys/types.h>

_Static_assert(sizeof(int) * CHAR_BIT == 32, "fixture requires audited C int");
_Static_assert(sizeof(size_t) * CHAR_BIT == 64, "fixture requires audited C size_t");
_Static_assert(sizeof(ssize_t) * CHAR_BIT == 64, "fixture requires audited POSIX ssize_t");

static int observed_status = 3;

size_t lace_fixture_scalar_width(void)
{
    return (size_t)4294967311ULL;
}

ssize_t lace_fixture_adjust_scalar(int value, size_t width)
{
    return value == 23 && width == (size_t)4294967311ULL ? (ssize_t)-37
                                                         : (ssize_t)5;
}

void lace_fixture_record_scalar(ssize_t result)
{
    observed_status = result == (ssize_t)-37 ? 0 : 2;
}

int lace_fixture_scalar_status(void)
{
    return observed_status;
}
