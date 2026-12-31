module

public import PCoeff.WordSum

/-! # Mass estimates for inclusions and a finite family of exceptions -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure

namespace Gauge
open Real
open scoped Classical
variable {ι : Type*} (G : Gauge ι) {p q : ℝ} {m n : ℕ}


theorem mass_subset (hp : p ∈ Icc G.a G.b) {E F : Set (Word ι n)} (h : E ⊆ F) :
    G.mass E p ≤ G.mass F p := by
  apply (G.sums hp E).tsum_le_tsum _ (G.sums hp F)
  intro w
  by_cases he : w ∈ E
  · simp [term,he,h he]
  rw [show G.term E p w = 0 from indicator_of_notMem he _]
  exact G.term_nn _ _ _

theorem mass_union (hp : p ∈ Icc G.a G.b) (E F : Set (Word ι n)) :
    G.mass (E ∪ F) p ≤ G.mass E p + G.mass F p := by
  unfold mass
  rw [← (G.sums hp E).tsum_add (G.sums hp F)]
  apply (G.sums hp _).tsum_le_tsum _ ((G.sums hp _).add (G.sums hp _))
  intro w
  by_cases he : w ∈ E
  · exact (G.term_le _ _ w).trans ((show G.wt p w = G.term E p w from
      (indicator_of_mem he _).symm).le.trans (le_add_of_nonneg_right (G.term_nn _ _ _)))
  by_cases hf : w ∈ F
  · simp [term,he,hf]
  simp [term,he,hf]

theorem mass_cover (hp : p ∈ Icc G.a G.b) {ι' : Type*}
    (s : Finset ι') (E : ι' → Set (Word ι n)) :
    G.mass (⋃ j ∈ s, E j) p ≤ ∑ j ∈ s, G.mass (E j) p := by
  induction s using Finset.induction_on with
  | empty => simp [mass,term]
  | @insert j s hj ih =>
    rw [Finset.set_biUnion_insert,Finset.sum_insert hj]
    exact (G.mass_union hp _ _).trans (add_le_add le_rfl ih)

end Gauge
end Pressure
end PMix.Fixed
