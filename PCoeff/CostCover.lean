module

public import PCoeff.SideCost

/-! # Finite covers of a family with fixed center -/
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

variable {l : ℕ}


variable {κ : Type*}

theorem cost_cover (hp : p ∈ Icc G.a G.b) (E : Set (Word ι (m+n+l)))
    (c : Word ι n) (S : Finset κ) (F : κ → Set (Word ι (m+n+l)))
    (h : ∀ (u : Word ι m) (v : Word ι l), u ∈ fibre E c v → ∃ i ∈ S, u ∈ fibre (F i) c v) :
    G.cost (m:=m) (l:=l) E c p ≤ ∑ i ∈ S, G.cost (m:=m) (l:=l) (F i) c p := by
  have hs : HasSum (fun v : Word ι l ↦ ∑ i ∈ S, G.bill (m:=m) (F i) c p v)
      (∑ i ∈ S, G.cost (m:=m) (l:=l) (F i) c p) := by
    clear h
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact (G.bill_sum hp _ _).hasSum.add ih
  rw [← hs.tsum_eq]
  apply (G.bill_sum hp E c).tsum_le_tsum _ hs.summable
  intro v
  simp only [bill,← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((G.mass_subset hp ?_).trans
    (G.mass_cover hp S (fun i ↦ fibre (m:=m) (F i) c v))) (G.wt_pos _ _).le
  intro u hu
  obtain ⟨i,hi,hf⟩ := h u v hu
  exact Set.mem_iUnion₂.mpr ⟨i,hi,hf⟩

def fit (n : ℕ) (f : Word ι m → Word ι l → Prop) : Set (Word ι (m+n+l)) :=
  {w | f ((triple ι m n l).symm w).2.2 ((triple ι m n l).symm w).2.1}

theorem fibre_fit (c : Word ι n) (u : Word ι m) (v : Word ι l)
    (f : Word ι m → Word ι l → Prop) :
    u ∈ fibre (fit n f) c v ↔ f u v := by
  unfold fibre fit
  simp only [mem_ofPred_eq,← triple_eq,Equiv.symm_apply_apply]

end Gauge
end Pressure
end PMix.Fixed
