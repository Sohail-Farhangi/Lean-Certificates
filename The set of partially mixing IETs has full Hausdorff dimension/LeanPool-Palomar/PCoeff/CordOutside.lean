module

public import PCoeff.CordAbove

/-! # A change of section removes the outer bracket hypothesis -/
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

variable {v : Fin k → ℝ}

namespace Thread
variable {e : Arrow (Fin k)} {C D : Fin k → List Bool} {y : Fin k → ℝ} {σ : Side}

open Rank
variable {α : Type} [Fintype α] {Y Z : α → ℝ} {F' : α → Fin k} {K : Fin k → List α} {m n : ℕ}

variable {P : Fin (n+1) → ℝ} {L : Fin (m+1) → ℝ} {I : Fin (n+1) → Fin k} {J : Fin (m+1) → Fin k}

variable {T : ℝ → ℝ}

variable {X : Fin k → ℝ} {M N : List (Arrow (Fin k))}

variable {f g : α → ℝ} {φ : ℝ → ℝ} {D' : Finset α} {u : ℝ}

variable {B' : Fin (m+1) → ℝ} {δ : ℝ}


theorem outside (hs : Start p)
    (hl : Walk p l q) (hw : Widths l x X) (hj : q.jump X w = -d)
    (hd : 0 < d) (hb : d ≤ b) (hwide : 2*b < X w)
    (ht : ∑ i, X i ≤ t) (ht' : t ∈ base x) (hb' : t-b ∈ base x)
    (hk : Match p x (c • (product ℝ l *ᵥ Pi.single w 1)) t (t-b)) :
    Match p x (product ℝ l *ᵥ Pi.single w 1) t (t-d) := by
  obtain ⟨r,z,hr,_,h,_⟩ := hs
  have ht'' : t-d ∈ base x :=
    ⟨hb'.1.trans (sub_le_sub_left hb _),(sub_le_self _ hd.le).trans_lt ht'.2⟩
  obtain ⟨M,y,j,hM,hY,ha,hv⟩ := pad hr h hw.positive
  have hh : Widths (M++l) y X := by
    apply (hM.append hl).width_iff.mpr
    refine ⟨(hl.width_iff.mp hw).1,?_⟩
    rw [product_append,← mulVec_mulVec,← (hl.width_iff.mp hw).2]
    exact (hM.width_iff.mp hY).2
  obtain ⟨U,hu,hf,hu'⟩ := (correspondence hM hr.1 hY ht' hb').mpr hk
  apply (correspondence hM hr.1 hY ht' ht'').mp
  rw [mulVec_mulVec,← product_append]
  rw [mulVec_smul,mulVec_mulVec,← product_append] at hu'
  exact reduce_above hr.1 (hM.append hl) hh hj hd hb hwide ht (ht'.2.le.trans ha)
    (hv l w) hu hf hu'

end Thread

end Hinge

end Prism
end PMix.Fixed
