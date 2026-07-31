#include <stdlib.h>

void lace_fixture_consume_unreachable(
    const unsigned char *bytes,
    size_t count,
    int marker)
{
    (void)bytes;
    (void)count;
    (void)marker;
}

int lace_fixture_later_argument_must_not_run(void)
{
    _Exit(77);
}
