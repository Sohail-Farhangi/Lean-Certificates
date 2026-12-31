module

public import PMix.SeenBoth

/-! # Approach to vertical translation along arbitrary subsequences -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



theorem approach (ht : 0 ≤ t) (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) :
    ∀ᵐ p ∂volume.restrict (domain u.val.1.1 u.val.1.2),
      Weak.Approaches (translate U ω t ∘ b) (A.flow u t) p := by
  filter_upwards [ae_restrict_mem (domain_meas _ _),
    ae_restrict_of_ae (generic_plane (A.layout u).field t),
    ae_restrict_of_ae (generic_plane (A.layout u).field 0)] with p hp hh hz
  have hy : 0 ≤ p.2 := by obtain ⟨_,_,h⟩ := hp; exact h.1
  have h0 : 0 < p.2 := hy.lt_of_ne fun he ↦ hz.2 (by rw [← he,add_zero]; exact
    (A.layout u).field.zero_mem)
  apply Weak.by_seq
  intro a ha z h
  exact (A.flow_limit (b := b ∘ a) ht (hbig.comp ha) (hb.comp ha) h hp hh.1 hh.2
    (h.snd_nhds.eventually (Ici_mem_nhds h0))).2.2

end Admitted
end PMix.Reversal.Atlas
