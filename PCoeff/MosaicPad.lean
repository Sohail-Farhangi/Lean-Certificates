module

public import PCoeff.MosaicValue
public import PCoeff.LineLoss

/-! # The fixed prefix supporting the exact loss formula -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}

variable {G F : Set ℝ}

variable {o : Fin k}

variable {u : List (Fin k)} {f g : ℝ → ℝ} {C : ℝ}


def Pad (p : Rows (Fin k)) (w : Fin k) (l : List (Arrow (Fin k))) :=
  ∃ I b L, Walk p I p ∧ p.top = L++[w] ∧ Buffer p w L b ∧ l = I++b

theorem Pad.walk (H : Pad p w l) : Walk p l p := by
  obtain ⟨_,_,_,hi,_,hb,rfl⟩ := H
  exact hi.append hb.walk

theorem Pad.large (H : Pad p w l) (h : Rail p w) (hx : ∀ i, 0 < x i) (hm : 0 < m)
    (hd : d = m * period p w x) (hD : 2*d ≤ x w) (i : Fin k) :
    2*d ≤ (product ℝ l *ᵥ x) i := by
  obtain ⟨I,b,L,hi,ht,hb,rfl⟩ := H
  have hr := hb.ready (h.initial_ready ht hx hm hd hD)
  rw [product_append,← mulVec_mulVec]
  exact (hr.long i (by simp)).trans (width_mono (hi.width_iff.mpr ⟨hr.pos,rfl⟩) _)

theorem Pad.expand (H : Pad p w l) (h : Axis p o w A B)
    (hx : ∀ i, 0 < x i) (hm : 0 < m) (hd : d = m * period p w x)
    (hD : 2*d ≤ x w) (hv : height p (laps w m - v) = 0)
    (z : Fin k → ℝ) :
    height p z ⬝ᵥ x -
      value p (product ℝ l *ᵥ x) (product ℝ l *ᵥ z) (product ℝ l *ᵥ v) (-d) =
        m * penalty p o w x z := by
  obtain ⟨I,b,L,hi,ht,hb,rfl⟩ := H
  have hr := hb.ready ((rail_of h).initial_ready ht hx hm hd hD)
  have hs (i) : |-d| ≤ (product ℝ b *ᵥ x) i := by
    rw [abs_neg,abs_of_nonneg hr.nonneg]
    exact (le_mul_of_one_le_left hr.nonneg (by norm_num : (1:ℝ) ≤ 2)).trans (hr.long i (by simp))
  simp only [product_append,← mulVec_mulVec]
  rw [conserve hi h.1 (hi.width_iff.mpr ⟨hr.pos,rfl⟩) _ _ hs]
  exact buffer_value hb h ht hx hm hd hD hv z

end Mosaic

end PMix.Fixed
