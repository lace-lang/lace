#include <stddef.h>
#include <stdlib.h>

void lace_fixture_mutate_unreachable(unsigned char *bytes, size_t count)
{
    (void)bytes;
    (void)count;
    _Exit(78);
}
