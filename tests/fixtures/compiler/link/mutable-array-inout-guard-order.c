/*
 * Reaching the later value argument before the earlier inout place's bounds
 * guard is a normal, distinctive failure. The correct program traps first.
 */

#include <stdlib.h>

void lace_fixture_forbidden_later_argument(void)
{
    _Exit(42);
}
