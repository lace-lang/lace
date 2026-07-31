/*
 * Production provider object for the checked-in Hello example.
 *
 * The sidecar owns no replacement implementation or test-only behavior. It
 * compiles the repository's provider as a distinct object so the fixture must
 * supply that artifact before the C system library that satisfies `write`.
 */
#include "../../../../stdlib/posix-provider.c"
