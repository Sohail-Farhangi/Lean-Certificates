module

public import PCoeff.DescentFirst

/-! # No indefinitely recurrent configuration on a positive top block -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

namespace Descent
variable {S : Finset (Fin k)} {R : Rows (Fin k) → (Fin k → ℝ) → Prop}

structure Closed (S : Finset (Fin k)) (R : Rows (Fin k) → (Fin k → ℝ) → Prop) : Prop where
  seed : ∃ q z, R q z
  valid : ∀ {q z}, R q z → q.Valid
  cone : ∀ {q z}, R q z → z ∈ Suspend.cone q
  active : ∀ {q z}, R q z → ∀ i ∈ S, 0 < Suspend.up q z i
  move : ∀ {q z}, R q z → ∃ p e, Step p e q ∧ e.winner ∈ S ∧ R p (e.matrix ℝ *ᵥ z)

theorem reduce (H : Closed S R) (hi : i ∈ S) (hr : R q z) (hl : Leading S q i) :
    ∃ F, Closed (S.erase i) F := by
  let d := Suspend.up q z i
  have hd : 0 < d := H.active hr i hi
  let V (p : Rows (Fin k)) (v : Fin k → ℝ) := R p v ∧ Leading S p i ∧ Suspend.up p v i = d
  let K := {t : ℝ | ∃ p v, V p v ∧ t = total p v}
  have hn : K.Nonempty := ⟨_,q,z,⟨hr,hl,rfl⟩,rfl⟩
  have hb : BddBelow K := by
    refine ⟨0,?_⟩
    rintro _ ⟨p,v,hv,rfl⟩
    exact total_nn (H.cone hv.1)
  let F (p : Rows (Fin k)) (v : Fin k → ℝ) := V p v ∧ total p v < sInf K + d
  refine ⟨F,?_,fun h ↦ H.valid h.1.1,fun h ↦ H.cone h.1.1,?_,?_⟩
  · obtain ⟨_,⟨p,v,hv,rfl⟩,ht⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right (sInf K) hd)
    exact ⟨p,v,hv,ht⟩
  · intro p v h j hj
    exact H.active h.1.1 j (Finset.mem_of_mem_erase hj)
  intro p v h
  obtain ⟨r,e,he,hm,hr⟩ := H.move h.1.1
  have hh := H.valid hr
  have ht := H.cone hr
  obtain ⟨ha,hc⟩ := h.1.2.1.back he hh hm v
  have hv : V r (e.matrix ℝ *ᵥ v) := ⟨hr,ha,hc.trans h.1.2.2⟩
  have hu : sInf K ≤ total r (e.matrix ℝ *ᵥ v) := csInf_le hb ⟨r,_,hv,rfl⟩
  have hp := h.2
  rw [budget he hh] at hp
  refine ⟨r,e,he,Finset.mem_erase.mpr ⟨?_,hm⟩,hv,
    (le_add_of_nonneg_right (height_nn ht e.winner)).trans_lt hp⟩
  intro h'
  rw [h'] at hp
  exact hp.not_ge (add_le_add hu (hv.2.2.symm.le.trans (up_le ht i)))

theorem impossible (H : Closed S R) : False := by
  induction S using Finset.strongInductionOn generalizing R with
  | _ S ih =>
    obtain ⟨q,z,h⟩ := H.seed
    obtain ⟨_,e,_,he,_⟩ := H.move h
    obtain ⟨i,hi,hl⟩ := leading (H.valid h) ⟨_,he⟩
    obtain ⟨_,hf⟩ := reduce H hi h hl
    exact ih (S.erase i) (Finset.erase_ssubset hi) hf

end Descent

end Strand

end Hinge

end Prism
end PMix.Fixed
