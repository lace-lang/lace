/*
 * A harmless native definition proves that the fixture harness can compile a
 * repository-owned C sidecar and pass its object through Lace's public build
 * request. Lace does not call this function; the fixture proves build/link
 * plumbing rather than foreign-call semantics.
 */
int lace_fixture_native_marker(void)
{
    return 17;
}
