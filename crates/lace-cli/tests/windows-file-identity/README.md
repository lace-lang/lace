# Windows File Identity Tests

With Windows LLVM available, run the tests through the production CLI manifest from the repository root.

```powershell
cargo test --locked -p lace-cli --lib cli::file_identity
```

On a Windows host without LLVM, the independent manifest compiles the same production file identity module and runs its unit tests.
This exercises Windows identity and named-pipe classification without linking the CLI.

```powershell
cargo test --locked --manifest-path crates/lace-cli/tests/windows-file-identity/Cargo.toml
```

## Live WSL Fixture

The ignored fixture test exercises the Win32 lookups that supply WSL legacy identity evidence.
Use a running WSL distribution whose Windows share provides legacy indexes for regular files.
The commands below create a source, its hard link, and a distinct file on the distribution's Linux filesystem.
Replace `Ubuntu` with the distribution name if needed.

```powershell
$fixture = (wsl -d Ubuntu -- mktemp -d /tmp/lace-file-identity.XXXXXX).Trim()
'source' | wsl -d Ubuntu -- tee "$fixture/source.lace" | Out-Null
wsl -d Ubuntu -- ln -- "$fixture/source.lace" "$fixture/hard-link.lace"
wsl -d Ubuntu -- cp -- "$fixture/source.lace" "$fixture/distinct.lace"
$share = (wsl -d Ubuntu -- wslpath -w $fixture).Trim()
$env:LACE_WSL_IDENTITY_SOURCE = Join-Path $share source.lace
$env:LACE_WSL_IDENTITY_HARD_LINK = Join-Path $share hard-link.lace
$env:LACE_WSL_IDENTITY_DISTINCT = Join-Path $share distinct.lace
cargo test --locked --manifest-path crates/lace-cli/tests/windows-file-identity/Cargo.toml compares_live_wsl_legacy_file_identities -- --ignored
```

The test opens each supplied path for metadata and checks that a repeated path confirms identity, a reported index shared by two paths remains inconclusive, and the distinct file is established as distinct.
After the test, remove the fixture files and their now-empty directory.

```powershell
wsl -d Ubuntu -- rm -- "$fixture/source.lace" "$fixture/hard-link.lace" "$fixture/distinct.lace"
wsl -d Ubuntu -- rmdir -- $fixture
```
