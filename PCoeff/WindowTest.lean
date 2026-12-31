module

public import PCoeff.WindowJoin

/-! # The two-sided languages meet the boundary test -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure

variable {ι X : Type*} {m n j : ℕ}

namespace Window
variable (W : Window ι X)


theorem test : Test W.safe W.allow W.bad where
  subset := W.safe_allow
  safe := fun _ _ hu hv ↦ W.append_safe hu hv
  necessary := fun _ _ hw ↦ W.append_allow hw
  charge n := by
    intro w hw
    by_cases hh : w ∈ W.safe n
    · exact Or.inl hh
    change ¬ ∀ x i, Reads W.letters x i w → ∀ a : ℕ, a < n → ¬ W.hit x (i+a) at hh
    push Not at hh
    obtain ⟨x,i,hr,a,ha,h⟩ := hh
    right
    by_cases hl : 2*a+1 ≤ n
    · refine Set.mem_iUnion₂.mpr ⟨a,Finset.mem_range.mpr (by omega),Or.inl ?_⟩
      apply slices_join (by omega)
      · exact W.slice_bad hw hr _ (by simpa using h)
      exact W.allow_slice hw _
    let j := n-a-1
    have hj : 2*j+1 ≤ n := by unfold j; omega
    refine Set.mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr (by omega),Or.inr ?_⟩
    apply slices_join (by omega)
    · exact W.allow_slice hw _
    apply W.slice_bad hw hr
    rwa [show i+((n-(2*j+1):ℕ):ℤ)+j = i+a by unfold j; omega]

end Window
end Pressure
end PMix.Fixed
