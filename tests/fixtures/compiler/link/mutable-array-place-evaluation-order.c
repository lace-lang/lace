/*
 * Mutable Array-place evaluation is observed outside Lace so the executable
 * catches reversal, duplication, or omission without relying on the selected
 * element values alone.
 */

static int next_expected_position = 0;
static int observation_failed = 0;

void lace_fixture_observe_mutable_array_step(int expected_position)
{
    if (expected_position != next_expected_position)
    {
        observation_failed = 1;
    }
    next_expected_position += 1;
}

int lace_fixture_mutable_array_order_status(void)
{
    return observation_failed || next_expected_position != 4;
}
