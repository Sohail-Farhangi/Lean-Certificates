module

public import PMix.CountMatch
public import PMix.SeenVertical

/-! # The short-crossing cocycle on converging planar charts -/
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



open PMix.Twist PMix.Sectors Period
open scoped Classical ComplexConjugate


def crossNow (U : Atlas n) (ω : ℕ → Fin U.L.m) (t : ℝ) (j : ℕ) :=
  tallyNow U ω j (delay U ω t j)

def crossThen (u : U.states ω) (t : ℝ) (p : Plane) :=
  (A.Frame u).tallyAt t ((A.Frame u).put p.1 p.2)

theorem steady_cross (hp : p ∈ domain u.val.1.1 u.val.1.2) :
    A.steady u t p = A.crossThen u t p := by
  obtain ⟨i,hi,hy⟩ := hp
  have he : (A.Frame u).ht ((A.Frame u).put p.1 p.2) = p.2 :=
    congrArg Prod.snd (Return.read_piece (A.Frame u) hi hy)
  unfold crossThen Board.Rows.tallyAt
  rw [he]
  rfl

theorem cross_approach (ht : 0 ≤ t) (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) :
    ∀ᵐ p ∂volume.restrict (domain u.val.1.1 u.val.1.2),
      Weak.Approaches (crossNow U ω t ∘ b) (A.crossThen u t) p := by
  filter_upwards [ae_restrict_mem (domain_meas _ _),
    ae_restrict_of_ae (generic_plane (A.layout u).field t),
    ae_restrict_of_ae (generic_plane (A.layout u).field 0)] with p hp hh hz
  have hy : 0 ≤ p.2 := by obtain ⟨_,_,h⟩ := hp; exact h.1
  have h0 : 0 < p.2 := hy.lt_of_ne fun he ↦ hz.2 (by rw [← he,add_zero]; exact
    (A.layout u).field.zero_mem)
  apply Weak.by_seq
  intro a ha z h
  rw [← A.steady_cross hp]
  refine tendsto_const_nhds.congr' (EventuallyEq.symm ?_)
  exact A.tallyNow_limit (b := b ∘ a) (k := delay U ω t ∘ b ∘ a) ht
    ((A.delay_limit ht).comp (hbig.comp ha)) (hb.comp ha) h hp hh.1 hh.2
    (h.snd_nhds.eventually (Ici_mem_nhds h0))

end Admitted
end PMix.Reversal.Atlas
