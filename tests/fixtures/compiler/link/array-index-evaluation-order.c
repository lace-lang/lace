/*
 * Array-index evaluation order is observed outside Lace so the executable
 * contract catches omission, duplication, and reversal of either operand.
 */

static int next_expected_position = 0;
static int observation_failed = 0;

void lace_fixture_observe_array_index(int expected_position)
{
    if (expected_position != next_expected_position)
    {
        observation_failed = 1;
    }
    next_expected_position += 1;
}

int lace_fixture_array_index_status(void)
{
    return observation_failed || next_expected_position != 2;
}
