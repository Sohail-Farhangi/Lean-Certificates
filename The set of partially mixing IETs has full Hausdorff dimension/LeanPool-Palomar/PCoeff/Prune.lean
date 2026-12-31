module

public import PCoeff.Witness

/-! # Pruning only finitely many forbidden words -/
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


theorem prune (hp : p ∈ Icc G.a G.b) {E : Set (Word ι n)} {s : ℝ}
    (h : G.mass E p < s) :
    ∃ F : Finset (Word ι n), (↑F : Set _) ⊆ Eᶜ ∧ G.mass (↑F : Set (Word ι n))ᶜ p < s := by
  let c := s - G.mass E p
  have hc : 0 < c := sub_pos.mpr h
  have hf := (G.all_summable hp n).hasSum
  obtain ⟨F,hF⟩ := (hf.eventually (lt_mem_nhds (sub_lt_self _ hc))).exists
  let J := F.filter (· ∉ E)
  refine ⟨J,fun w hw ↦ (Finset.mem_filter.mp hw).2,?_⟩
  have hi : (↑J : Set _)ᶜ ⊆ E ∪ (↑F : Set _)ᶜ := by
    intro w hw
    by_cases he : w ∈ E
    · exact Or.inl he
    exact Or.inr fun h ↦ hw (Finset.mem_filter.mpr ⟨h,he⟩)
  apply lt_of_le_of_lt ((G.mass_subset hp hi).trans (G.mass_union hp _ _))
  have he : (∑ w ∈ F, G.wt p w) + G.mass (↑F : Set (Word ι n))ᶜ p = ∑' w : Word ι n, G.wt p w := by
    rw [sum_eq_tsum_indicator,mass]
    change G.mass (↑F : Set (Word ι n)) p + G.mass (↑F : Set (Word ι n))ᶜ p = _
    unfold mass
    rw [← (G.sums hp (↑F : Set (Word ι n))).tsum_add (G.sums hp (↑F : Set (Word ι n))ᶜ)]
    apply tsum_congr
    intro w
    by_cases hw : w ∈ F <;> simp [term,hw]
  change (∑' w : Word ι n, G.wt p w) - c < ∑ w ∈ F, G.wt p w at hF
  unfold c at hF
  linarith

end Gauge
end Pressure
end PMix.Fixed
