/*
 * The sidecar records only the sequence of opaque observation calls. It never
 * receives a Lace Int value, so passing this proof cannot conflate target-Lace
 * arithmetic with the C ABI.
 */

static int next_expected_position = 0;
static int observation_failed = 0;

void lace_fixture_observe_checked_int_operand(int expected_position)
{
    if (expected_position != next_expected_position)
    {
        observation_failed = 1;
    }
    next_expected_position += 1;
}

int lace_fixture_checked_int_operand_status(void)
{
    return observation_failed || next_expected_position != 4;
}
