import Gap.QuickSound
import Gap.Blocks.D0
import Gap.Blocks.D1
import Gap.Blocks.D2
import Gap.Blocks.D3
import Gap.Blocks.D4
import Gap.Blocks.D5
import Gap.Blocks.D6
import Gap.Blocks.D7
import Gap.Blocks.D8
import Gap.Blocks.D9
import Gap.Blocks.D10
import Gap.Blocks.D11
import Gap.Blocks.D12
import Gap.Blocks.D13
import Gap.Blocks.D14
import Gap.Blocks.D15

namespace Gap

theorem kernelAssembly : checkAssembly = true := by
  apply List.all_eq_true.mpr
  intro d hd
  have h : d < 16 := List.mem_range.mp hd
  rw [← quickBlock_eq]
  have casesD : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 ∨ d=10 ∨ d=11 ∨ d=12 ∨ d=13 ∨ d=14 ∨ d=15 := by omega
  rcases casesD with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact match0
  · exact match1
  · exact match2
  · exact match3
  · exact match4
  · exact match5
  · exact match6
  · exact match7
  · exact match8
  · exact match9
  · exact match10
  · exact match11
  · exact match12
  · exact match13
  · exact match14
  · exact match15

theorem kernel_entries (D i j : ℕ) (hD : D < 16)
    (hi : i < (gens D).length) (hj : j < (gens D).length) :
    matchEntry D i j := unpack kernelAssembly D i j hD hi hj

#print axioms kernelAssembly
#print axioms kernel_entries
end Gap
