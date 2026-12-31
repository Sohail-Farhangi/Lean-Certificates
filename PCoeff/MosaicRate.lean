module

public import PCoeff.MosaicStretch

/-! # Length and width of an excursion with twice n turns -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
open Return Radial PMix.SectionMap PMix.Marker PMix.Fixed.Pencil
variable {k n m : ℕ} {r p : Rows (Fin k)} {A J l b q : List (Arrow (Fin k))}
  {x y z v f τ : Space k} {s t u a c d D R M δ : ℝ} {i j w o : Fin k}
  {U V : List (Fin k)} {H : Block p A J 1}

variable (C : Return.Cut p A J) (hs : Standard p) (hb : Bent p) (hw : Swept p A)


theorem tour_length (h : Axis p o w U V) (hq : growsAt p w (V++[o]) (2*n) q)
    (hn : 0 < n) :
    Speed.length q ≤ (k + 2 * period p w 1) * n := by
  have he : Speed.length q = ∑ i, (product ℝ q *ᵥ (1 : Space k)) i := by
    rw [Speed.length_eq,Finset.sum_comm]
    simp [mulVec,dotProduct]
  rw [he,stretch_eq h hq]
  simp only [stretch,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,show ∑ i, atom w i = 1 by simp [atom],mul_one,Pi.one_apply,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  have h₁ : (k:ℝ) ≤ k*n :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hn)
  linarith only [h₁]

def rate (p : Rows (Fin k)) (w : Fin k) (l A : List (Arrow (Fin k))) :=
  Speed.length l * ((k + 2 * period p w 1) * Speed.length A)

include C in
theorem gap_bound (h : Axis p o w U V) (hq : growsAt p w (V++[o]) (2*n) q)
    (hf : spell H = l++(q++A)) (hn : 0 < n) :
    Speed.length (spell H) ≤ rate p w l A * n := by
  have : NeZero k := C.ne
  rw [hf]
  refine (Speed.length_upper (hq.1.append C.left) l).trans ?_
  rw [rate,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Speed.length_pos _).le
  rw [mul_right_comm]
  exact (Speed.length_upper C.left q).trans
    (mul_le_mul_of_nonneg_right (tour_length h hq hn) (Speed.length_pos _).le)

end Mosaic

end PMix.Fixed
