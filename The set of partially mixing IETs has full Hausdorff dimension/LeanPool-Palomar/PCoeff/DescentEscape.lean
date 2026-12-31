module

public import PCoeff.DescentLoser
public import PCoeff.DescentArms

/-! # Limiting configurations cannot be trapped in the narrow block -/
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

variable {D E : ℕ → ℝ} {W Z : ℕ → Fin k → ℝ}


theorem Germ.next (h : Germ S q z) (hne : S.Nonempty) (hz : ∑ i, z i ≠ 0) :
    ∃ p e, Step p e q ∧ e.side = side z ∧ (e.winner ∈ S → e.loser ∈ S) ∧
      Germ S p (e.matrix ℝ *ᵥ z) := by
  obtain ⟨D,E,W,Z,H⟩ := h
  obtain ⟨p,e,hs,hb⟩ := H.next hne hz
  have he := hb.exists.choose_spec.1
  have ht := H.loser hb (winner_ne he H.data.1 H.data.2 hs hz)
  exact ⟨p,e,he,hs,ht,_,_,_,_,H.back hb ht⟩

theorem Germ.escape (h : Germ S q z) (hne : S.Nonempty) (hw : Wild S z)
    (hu : ∀ i ∈ S, 0 < Suspend.up q z i) : ¬ Armed S q z := by
  intro ha
  let R (p : Rows (Fin k)) (v : Fin k → ℝ) :=
    Germ S p v ∧ Wild S v ∧ Armed S p v ∧ ∀ i ∈ S, 0 < Suspend.up p v i
  apply impossible (S:=S) (R:=R)
  refine ⟨⟨q,z,h,hw,ha,hu⟩,fun ht ↦ ht.1.data.1,fun ht ↦ ht.1.data.2,
    fun ht ↦ ht.2.2.2,?_⟩
  rintro r v ⟨H,hv,hA,hU⟩
  obtain ⟨p,e,he,hs,hl,hp⟩ := H.next hne hv.sum
  have hm := hA.winner he hs hv.sum
  exact ⟨p,e,he,hm,hp,hv.back hm (hl hm),armed_pre he hm (hl hm) _,
    fun i hi ↦ up_pre he hp.data.1 hs (hU i hi)⟩

end Descent

end Strand

end Hinge

end Prism
end PMix.Fixed
