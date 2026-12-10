# this package is produced by calling `cabal2nix .`
# and then doing the following:
# add an agda2hs argument
# add buildTools = [agda2hs];
# add preBuild (see below) that generates the Haskell code with agda2hs
{ mkDerivation, base, lib, agda2hs }:
mkDerivation {
  pname = "scope";
  version = "0.1.0.0";
  src = ./.;
  buildTools = [ agda2hs ];
  # Agda writes interface files next to its primitive library, which lives in
  # the read-only Nix store. Build against a writable copy instead.
  preBuild = ''
    agdaDataDir=$(agda2hs --print-agda-data-dir)
    writableAgdaDataDir="$TMPDIR/agda2hs-data"
    mkdir -p "$writableAgdaDataDir"
    cp -R "$agdaDataDir/." "$writableAgdaDataDir/"
    chmod -R u+w "$writableAgdaDataDir"
    export Agda_datadir="$writableAgdaDataDir"

    make alllib
  '';
  libraryHaskellDepends = [ base ];
  license = lib.licenses.unlicense;
}
