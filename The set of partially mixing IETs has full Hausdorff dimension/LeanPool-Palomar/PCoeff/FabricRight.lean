module

public import PCoeff.FabricCoords

/-! # The two rightmost edge pieces lie on one vertical orbit -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

namespace Sheet
variable (B : Sheet k)


theorem small (hu : u ∈ Ioc 0 B.d) (i : Fin k) : B.w i-u ∈ Ico 0 (B.w i) :=
  ⟨sub_nonneg.mpr (hu.2.trans (B.room.wide _)),sub_lt_self _ hu.1⟩

theorem right_zero (hu : u ∈ Ioc 0 B.d) (y : ℝ) :
    B.put (B.L B.a + B.w B.a - u) (B.r B.a+y) =
      B.put (B.L B.b + B.w B.b - u) y := by
  have hi : B.L B.b + B.w B.b = B.W := B.top_sum _
  have hj : B.R B.a + B.w B.a = B.W := B.bottom_sum _
  have he := B.over (B.small hu B.a) y
  rwa [← add_sub_assoc,← add_sub_assoc,hj,← hi] at he

theorem right_stack (q : Strip B.extent) (hu : u ∈ Ioc 0 B.d) :
    B.lay (B.stack q) (B.w (B.stack q).val.1-u) =
      B.put (B.L q.val.1 + B.w q.val.1 - u) q.val.2 := by
  rw [B.lay_in _ (B.small hu _)]
  change B.put (B.L (unstackRaw B.a B.b B.r q.val).1 +
    (B.w (unstackRaw B.a B.b B.r q.val).1-u)) (unstackRaw B.a B.b B.r q.val).2 = _
  unfold unstackRaw
  split
  · rename_i h
    rw [h.1]
    simpa only [add_sub_cancel,add_sub_assoc] using
      (B.right_zero hu (q.val.2-B.r B.a)).symm
  rw [add_sub_assoc]

theorem right_bottom (hi : i ≠ B.b) (hu : u ∈ Ioc 0 B.d) (y : ℝ) :
    B.put (B.L i + B.w i - u) (B.extent i+y) =
      B.put (B.R (B.other i)-u) y := by
  by_cases h : i = B.a
  · subst i
    rw [B.other_first,B.step' B.neq.symm,extent,stackHeight,ite_eq_right B.neq,ite_eq_left rfl,
      add_assoc (B.r B.a),B.right_zero hu,add_sub_assoc,add_sub_assoc,B.over (B.small hu B.b)]
  rw [B.other_mid h hi,B.step' h,extent,stackHeight,ite_eq_right hi,ite_eq_right h,
    add_sub_assoc,add_sub_assoc,B.over (B.small hu i)]

end Sheet

end Fabric

end PMix.Fixed
