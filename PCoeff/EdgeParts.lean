module

public import PCoeff.EdgeJump
public import PCoeff.EdgeFinite

/-! # Every interior match is counted by the finite strip score -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}

variable {u w : List (Fin k)} {v : Fin k → ℝ}

variable {s : ℝ} {L : List (Fin k)}

open PMix.Fixed.Clock.Score
variable {D : Finset (List (Fin k))}


theorem fits_class (he : ∀ w, w ∈ D ↔ w ∈ eligible p v) (h : D.Nonempty) :
    Fits p D := by
  obtain ⟨u,hu⟩ := h
  have hh := (he u).mp hu
  refine ⟨u,hu,hh.1,fun w hw ↦ ?_⟩
  unfold same
  rw [show vector w - vector u = (vector w - v) - (vector u - v) by abel]
  change row p _ = _
  rw [map_sub]
  change height p _ - height p _ = _
  rw [((he w).mp hw).2,hh.2,sub_self]

theorem eq_parts (hp : p.Valid) (hx : ∀ i, 0 < x i) (hs : s = p.jump x ⬝ᵥ v)
    (he : ∀ w, w ∈ D ↔ w ∈ eligible p v) (i : Fin k) :
    good p x v s ∩ inset p.top x i s =
      (fun t ↦ t + -max s 0) ⁻¹' parts p D x i := by
  ext t
  change _ ↔ t + -max s 0 ∈ ⋃ w ∈ D, strip p i w x
  rw [← sub_eq_add_neg,Set.mem_iUnion₂]
  change _ ↔ ∃ w, ∃ _ : w ∈ D, first s t ∈ strip p i w x
  constructor
  · rintro ⟨⟨_,_,w,hw,hf,hv⟩,hi⟩
    exact ⟨w,(he w).mpr ⟨hw,hv⟩,(mem_strip hp hx).mpr
      ⟨(in_inset.mp hi).1,_,(in_inset.mp hi).2,hf⟩⟩
  rintro ⟨w,hw,ht⟩
  obtain ⟨ha,b,hb,hf⟩ := (mem_strip hp hx).mp ht
  obtain ⟨hne,hv⟩ := (he w).mp hw
  have hb' : b = last s t := by rw [endpoint hp hx hf,jump_eq hp hv,diff,hs]
  subst b
  have hh := piece_subset_base hp.1 (fun i ↦ (hp.2.2 i).1) hx i
  exact ⟨⟨hh ha,hh hb,w,hne,hf,hv⟩,in_inset.mpr ⟨ha,hb⟩⟩

end Edge

end PMix.Fixed
