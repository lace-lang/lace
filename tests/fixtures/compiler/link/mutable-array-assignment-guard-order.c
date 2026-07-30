/*
 * Reaching the assignment's right-hand side before its destination guard is a
 * normal, distinctive failure. The correct program traps in Lace first.
 */

#include <stdlib.h>

void lace_fixture_forbidden_assignment_rhs(void)
{
    _Exit(41);
}
