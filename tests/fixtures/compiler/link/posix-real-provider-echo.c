/*
 * Production POSIX provider object for the real-system smoke proof.
 *
 * Unlike the scripted transition fixture, this object does not replace read or
 * write. Those unresolved references are intentionally satisfied by the later
 * `dynamic-library=c` input, preserving the fixture's declared native-input
 * order. The helper clobbers ambient errno before exposing the target header's
 * EBADF value, so Lace checks a stored typed result rather than process state
 * and does not assume the error code's numeric representation.
 */
#include "../../../../stdlib/posix-provider.c"

int lace_fixture_ebadf(void)
{
    errno = EINVAL;
    return EBADF;
}
