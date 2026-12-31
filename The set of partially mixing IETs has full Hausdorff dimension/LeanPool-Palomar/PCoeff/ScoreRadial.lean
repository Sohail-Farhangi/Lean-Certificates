module

public import PCoeff.ScorePositive

/-! # Signed score data on radially extended patches -/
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


theorem bi_scale (B : Kernel k) (s t : ℝ) (x y : Space k) :
    B (s • x) (t • y) = s * (t * B x y) := by
  simp only [map_smul,_root_.smul_apply,smul_eq_mul]
  ring

include C hs
theorem gain_one (hx : x ∈ slice J) (hy : y ∈ source p A) : 0 < Z.gain x y := by
  have hy' := source_base C hs hy
  rw [Z.gain_apply]
  refine mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le (Z.period_one C hx))) ?_
  have e := taller Z.pad.walk hs.1 Z.pos (height_nn hy'.1) I.b
  rw [hy'.2] at e
  exact zero_lt_one.trans_le e

include hb hw in
theorem ray_pos (hx : x ∈ rays (slice J)) (hy : y ∈ rays (source p A)) :
    0 < Z.gain x y ∧ 0 < Z.fee x y := by
  obtain ⟨s,hs',x,h₁,rfl⟩ := mem_rays.mp hx
  obtain ⟨t,ht,y,h₂,rfl⟩ := mem_rays.mp hy
  rw [bi_scale,bi_scale Z.fee]
  have ha := zero_lt_one.trans_le hs'.1
  have hb' := zero_lt_one.trans_le ht.1
  exact ⟨mul_pos ha (mul_pos hb' (Z.gain_one C hs h₁ h₂)),
    mul_pos ha (mul_pos hb' (Z.fee_pos' C hs hb hw h₁ h₂))⟩

end Bridge

end Mosaic

end PMix.Fixed
