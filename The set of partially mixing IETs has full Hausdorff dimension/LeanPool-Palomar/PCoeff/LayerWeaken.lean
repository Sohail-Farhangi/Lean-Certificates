module

public import PCoeff.LayerReturn
public import PCoeff.LayerWeight

/-! # Success for a multiple implies success for the primitive comparison -/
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

namespace Rank
open Finset
variable {m n : ℕ} {f g h u y : Fin n → ℝ} {A' B' : Fin n → Fin k}

variable {T : ℝ → ℝ} {P Q R : Fin (n+1) → ℝ}

variable {X Y : Fin k → ℝ}

variable {N : ℕ} {L : Fin (N+1) → ℝ} {D : Fin (n+1) → Fin k} {E : Fin (N+1) → Fin k}

variable {φ : Fin (N+1) ≃ Fin (n+1) × Fin m}


theorem weaken (h : Walk p l q) (hp : p.Valid) (hr : Faithful p)
    (hx : ∀ i, 0 < x i) (hw : Widths l x X) (he : q.jump X w = -d)
    (hd : 0 < d) (hm : 0 < m) (hl : m*d+d < X w) :
    good p x ((m:ℝ) • (product ℝ l *ᵥ Pi.single w 1)) (-(m*d)) ⊆
      good p x (product ℝ l *ᵥ Pi.single w 1) (-d) := by
  intro t ht
  have h₁ : 0 ≤ (m:ℝ)*d := by positivity
  simp only [good,Set.mem_ofPred_eq,Edge.first,Edge.last,neg_neg,max_eq_left h₁,
    max_eq_right (neg_nonpos.mpr h₁),max_eq_left hd.le,max_eq_right (neg_nonpos.mpr hd.le),
    sub_zero] at ht ⊢
  obtain ⟨ht,hb,U,_,hu,hv⟩ := ht
  obtain ⟨V,hn,hf,he'⟩ := primitive h hp hx hw he hd hm hl hu (sub_eq_zero.mp (hr _ hv))
  have hi : d ≤ (m:ℝ)*d := le_mul_of_one_le_left hd.le
    (by exact_mod_cast (show 1 ≤ m from hm))
  refine ⟨ht,⟨hb.1.trans (sub_le_sub_left hi _),(sub_le_self _ hd.le).trans_lt ht.2⟩,
    V,hn,hf,?_⟩
  rw [he',sub_self]
  exact map_zero (row p)

end Rank

end Hinge

end Prism
end PMix.Fixed
