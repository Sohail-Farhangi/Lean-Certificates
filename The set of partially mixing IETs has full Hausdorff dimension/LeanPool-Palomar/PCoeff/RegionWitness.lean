module

public import PCoeff.TraverseReturn

/-! # A large interval contains a comparison start in its protected interior -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}


namespace Region
variable {Q : ℝ}

theorem witness (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hQ : 0 ≤ Q)
    (he : share Gᶜ (base x) + |s| + 2*Q < x i) :
    ∃ t ∈ G, position p.top x i + Q ≤ first s t ∧
      first s t + Q < position p.top x i + x i := by
  let a := position p.top x i + Q + |s|
  let b := position p.top x i + x i - Q
  have hs : 0 ≤ |s| := abs_nonneg _
  have hi : share Gᶜ (base x) < b-a := by unfold a b; linarith
  have hg : 0 ≤ share Gᶜ (base x) := measureReal_nonneg
  have hh : ¬ Ico a b ⊆ Gᶜ := by
    intro h
    have hm : Ico a b ⊆ Gᶜ ∩ base x := by
      intro t ht
      refine ⟨h ht,piece_subset_base hp.1 (fun j ↦ (hp.2.2 j).1) hx i ?_⟩
      rw [piece,mem_Ico]
      have hh := ht.1
      have hh' := ht.2
      unfold a at hh
      unfold b at hh'
      constructor <;> linarith
    have hm' := measureReal_mono hm (measure_ne_top_of_subset inter_subset_right (finite_base _))
    rw [measureReal_def,Real.volume_Ico,ENNReal.toReal_ofReal (hg.trans hi.le)] at hm'
    exact hi.not_ge hm'
  obtain ⟨t,ht,ht'⟩ := Set.not_subset.mp hh
  refine ⟨t,not_not.mp ht',?_,?_⟩
  · exact le_sub_iff_add_le.mpr ((add_le_add le_rfl (max_le (le_abs_self s) hs)).trans ht.1)
  exact lt_sub_iff_add_lt.mp ((first_le _ _).trans_lt ht.2)

end Region

end Traverse
end PMix.Fixed
