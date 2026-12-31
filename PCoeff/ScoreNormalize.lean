module

public import PCoeff.ScoreRadial
public import PCoeff.ScoreMargin

/-! # Removing the radial variables from the score test -/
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

namespace Bridge
variable {I : Marks p} (Z : Bridge p A J I)

open Incidence

variable {X Y E : Set (Space k)} {μ ν : Measure (Space k)} {ε V₀ : ℝ}


theorem normalize_mark (ht : t ∈ Icc (1:ℝ) 2)
    (hh : Clear p I.b z M (2*δ) (Z.head (t • x))) :
    Clear p I.b z M δ (Z.head x) := by
  intro l hl hu
  have he : 2*δ ≤ |Z.mark z l (t • x)| := hh l hl hu
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_nonneg (zero_le_one.trans ht.1)] at he
  change δ ≤ |Z.mark z l x|
  exact le_of_mul_le_mul_left (he.trans (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)))
    (by norm_num)

theorem normalize_tune (hs : s ∈ Icc (1:ℝ) 2) (ht : t ∈ Icc (1:ℝ) 2)
    (hh : Z.score (n*u) u (s • x) (t • y) = 0) :
    Z.target n x y u := by
  rw [bi_scale] at hh
  exact (Z.tune n x y u).mp ((mul_eq_zero.mp
    ((mul_eq_zero.mp hh).resolve_left (zero_lt_one.trans_le hs.1).ne')).resolve_left
      (zero_lt_one.trans_le ht.1).ne')

end Bridge

end Mosaic

end PMix.Fixed
