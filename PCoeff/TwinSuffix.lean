module

public import PCoeff.TourBand
public import PCoeff.TourSuffix
public import PCoeff.TwinBand

/-! # Uniform symmetric bounds at the end of a swept walk -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Order
open PMix.Rauzy
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l : List (Arrow (Fin k))} {x : Fin k → ℝ} {u : ℝ} {a b i : Fin k}
  {A B V W : List (Fin k)}

open Matrix Finset
open scoped Matrix
variable {j : Fin k} {v : List (Arrow (Fin k))}

open PMix.Fixed.Suspend
variable {s : Side} {y z : Fin k → ℝ}


theorem Axis.twin_normal {n : ℕ} (h : Axis p a b A B) (hl : growsAt p b (B++[a]) n l)
    (hv : growsAt p a (A++[b]) 1 v) (hx : x ∈ baseSet p)
    (hn : 8 ≤ n * Suspend.up p x b) :
    ∃ g, (Speed.length (l++v))⁻¹ ≤ g ∧ TwinBand p a b (act p (l++v) x) g := by
  have hw := hl.1.append hv.1
  have ht := total_mono hw h.1 hx.1
  have hu := total_bound hw h.1 hx.1
  rw [hx.2] at ht hu
  rw [mul_one] at hu
  have hs := zero_lt_one.trans_le ht
  refine ⟨_,?_,(h.twin hl hv hx hn).scale (inv_pos.mpr hs)⟩
  have h' := one_div_le_one_div_of_le hs hu
  simp only [one_div] at h'
  exact h'.trans (le_mul_of_one_le_right (inv_pos.mpr hs).le (by linarith))

theorem Axis.twin_suffix (h : Axis p a b A B) (C : Return.Cut p l l) :
    ∃ w, Walk p w p ∧ Sweep p w ∧ ∀ x ∈ Return.source p (l++w),
      ∃ g, (Speed.length w)⁻¹ ≤ g ∧ TwinBand p a b x g := by
  have : NeZero k := C.ne
  obtain ⟨n,hn⟩ := exists_nat_gt (8*Speed.length l)
  obtain ⟨t,v,ht,hv,hs⟩ := h.adjust n
  refine ⟨_,ht.1.append hv.1,hs,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [act_append C.left (ht.1.append hv.1) h.1 hx]
  apply h.twin_normal ht hv (act_base C.left h.1 hx)
  have he := Return.source_floor C h.standard (show act p l x ∈ Return.source p l from ⟨x,hx,rfl⟩) b
  rw [height_eq,show dn p (act p l x) b = 0 by simp [dn,h.2.2.2,position],add_zero] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (n+1)))
  rw [← div_eq_mul_inv,le_div_iff₀ (Speed.length_pos l),Nat.cast_succ]
  linarith

end Order

end PMix.Fixed
