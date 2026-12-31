module

public import PCoeff.CordInside
public import PCoeff.CordOutside

/-! # Every multiple match gives a primitive match, without full rank -/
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


theorem weaken (h : Walk p l q) (hp : p.Valid) (hr : Start p)
    (hw : Widths l x X) (he : q.jump X w = -d) (hd : 0 < d)
    (htop : q.top = A ++ [w] ∨ q.bottom = A ++ [w]) (hz : ∀ i, 0 < height q z i)
    (hi : d ≤ b) (hl : 2*b < X w) :
    good p x (c • (product ℝ l *ᵥ Pi.single w 1)) (-b) ⊆
      good p x (product ℝ l *ᵥ Pi.single w 1) (-d) := by
  intro t ht
  have h₁ : 0 ≤ b := hd.le.trans hi
  simp only [good,Set.mem_ofPred_eq,Edge.first,Edge.last,neg_neg,max_eq_left h₁,
    max_eq_right (neg_nonpos.mpr h₁),max_eq_left hd.le,max_eq_right (neg_nonpos.mpr hd.le),
    sub_zero] at ht ⊢
  obtain ⟨ht,hb,hm⟩ := ht
  refine ⟨ht,⟨hb.1.trans (sub_le_sub_left hi _),(sub_le_self _ hd.le).trans_lt ht.2⟩,?_⟩
  rcases le_or_gt (∑ i, X i) t with h₀|h₀
  · exact outside hr h hw he hd hi hl h₀ ht hb hm
  have hu : t ∈ base X := ⟨ht.1,h₀⟩
  have hv : t-b ∈ base X := ⟨hb.1,(sub_le_self _ h₁).trans_lt h₀⟩
  have hv' : t-d ∈ base X := ⟨hb.1.trans (sub_le_sub_left hi _),(sub_le_self _ hd.le).trans_lt h₀⟩
  rw [← mulVec_smul] at hm
  exact (correspondence h hp hw hu hv').mpr (inside (h.valid hp) (hr.after h).simple htop hz
    (h.width_iff.mp hw).1 he ((correspondence h hp hw hu hv).mp hm))

end Thread

end Hinge

end Prism
end PMix.Fixed
