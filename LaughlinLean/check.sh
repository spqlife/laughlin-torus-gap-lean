#!/usr/bin/env bash
# From the project root run "lake env bash check.sh".
set -euo pipefail
cd "$(dirname "$0")"
build_dir="${GAP_BUILD:-$PWD/local-build}"
mkdir -p "$build_dir/Gap/Blocks"
export LEAN_PATH="$build_dir:${LEAN_PATH:-}"
lean --version
module() {
    echo "Checking Gap.${1//\//.}"
    lean -s 65536 -o "$build_dir/Gap/$1.olean" "Gap/$1.lean"
}
for f in Schur Coins Aux0 Aux1 Aux2 Aux3 Four Coeff Three Closure Assemble Comparison Quick QuickSound; do
    module "$f"
done
# Serial by default. Two independent workers are optional for the smaller blocks.
if [[ "${GAP_JOBS:-1}" == 2 ]]; then
    (for d in 0 2 4 6 8 10; do module "Blocks/D$d"; done) &
    pid=$!
    for d in 1 3 5 7 9 11; do module "Blocks/D$d"; done
    wait "$pid"
    for d in {12..15}; do module "Blocks/D$d"; done
else
    for d in {0..15}; do module "Blocks/D$d"; done
fi
for f in Kernel Gram Sharp Bridge Certified Expansion Normalization Moment Disk Refined; do
    module "$f"
done
for f in Ordering Occupation Fock Orbitals Polarization Mixture Local Field Contact Hamiltonian Frame Spectrum Sector; do
    module "$f"
done
for f in Copies Fold Shift Lattice SquareFrame Double Cross Polar Radial Gaussian Angular OrbitSeries ContactDisk Small TorusGram Exchange Torus; do
    module "$f"
done
for f in Gauge CircleModes Tiling GaussianMean Landau Squared Reproduce KernelTail JetBound Relative DiagonalGram LowModes SinglePlane ParityModes Cocycle HolomorphicIntegral CenterShift ChargeThree TransportCenter ExchangeRadial ExchangeFubini Transport MixSeries TotalParseval MovingThree ThreeMix AnnihilationSeries TripleSlice SliceRotation SliceLaw TripleRow TripleBudget LandauGap; do
    module "$f"
done
for f in SymmetricSpan PowerSym QuadSeries QuadSymmetry Generators GeneratorDiagonal BinOrtho PolynomialTrace ChannelTrace ChannelWeights FourShift RadialSeries TwoSeries FourModes CoefficientPolarization PolarGram ThreeGram TriangularModes FlowShift PhiGram ClusterMass AuxWeights NormalOrder TableSums FourBlock ThreeBlock AuxiliaryRow LandauChannels ThetaOrbitals ThetaProduct ThetaGaussian ThetaImages ThetaPoisson ThetaModel HalfFilling; do
    module "$f"
done
lean -s 65536 Gap.lean
lean -s 65536 verification/Inspect.lean
mkdir -p "$build_dir/Extension"
for f in Reconstruction ThetaBasis Wave Onto Slices Factors Magnetic States Unitary Conclusion Equivalence Polarized Center RelativeCenter KernelBridge; do
    echo "Checking Extension.$f"
    lean -s 65536 -o "$build_dir/Extension/$f.olean" "Extension/$f.lean"
done
lean -s 65536 V8.lean
lean -s 65536 V81.lean
lean -s 65536 V81Bridge.lean
lean -s 65536 verification/Inspect81.lean
lean -s 65536 verification/InspectV8.lean
if [[ "${1:-}" == "--extras" ]]; then
    echo "Additional kernel checks (not imported into Gap)"
    lean -s 65536 Optional/Fast.lean
    lean -s 65536 Optional/Sample.lean
fi
