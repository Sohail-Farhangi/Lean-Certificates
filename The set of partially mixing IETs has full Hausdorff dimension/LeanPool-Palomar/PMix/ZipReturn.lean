module

public import PMix.ZipRescale

/-! # Return charts with possibly different coordinate fields -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    {X : Type*} {P : ℝ → ℝ → X} {H : Motion X} {d : ℝ}

variable {J : Subfield ℝ} {f : J} {T : Board f n} {c : ℝ}

structure Return (B : Board e n) (T : Board f n) (c : ℝ) : Prop where
  pos : 0 < c
  path : ∃ l, Walk (reversal n) l (reversal n) ∧
    B.w = product ℝ l *ᵥ (c • T.w) ∧ c⁻¹ • T.r = B.r ᵥ* product ℝ l

namespace Return
variable (F : Return B T c) (C : B.Rows)
include F

theorem recoded (hd : d ≤ f) (he : c*d ≤ e) :
    Chart (scaled C.H c) (represent C.put c) d (reversal n) T.w (inc n T.a) := by
  obtain ⟨l,hl,hx,hy⟩ := F.path
  have hw : Widths l B.w (c • T.w) :=
    hl.width_iff.mpr ⟨fun i ↦ mul_pos F.pos (T.pos i),hx⟩
  obtain ⟨b,hb,h⟩ := (initial C he).walk hl (reversal_valid n) hw (fun i ↦
    mul_le_mul_of_nonneg_left (hd.trans (T.wide i).le) F.pos.le)
  have hz : b = c⁻¹ • inc n T.a := by
    apply roof_injective T.odd.add_one
    rw [h,roof_inc B.vert,roof_smul,roof_inc T.vert,hy]
  rw [hz] at hb
  exact hb.rescale F.pos

end Return
end PMix.Zip
