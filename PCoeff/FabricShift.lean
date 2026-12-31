module

public import PCoeff.FabricChart
public import PMix.ZipLong

/-! # Westward motion in any chart with the same signed heights -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

variable {X : Type*} {P : ℝ → ℝ → X} {H : Motion X} {c h : ℝ}
  {l : List (Arrow (Fin k))} {q : Rows (Fin k)} {w : Fin k → ℝ}


variable {a : ℝ} (Z : PMix.Zip.Chart H P d p x z)

include Z

theorem chart_west_low (j : Fin k) (ha : a ∈ Ioc 0 d) (hw : a ≤ x j)
    (hu : u ∈ Ico 0 a) (hy : y ∈ Ico 0 (L p z j)) :
    H.move (-a) (P (L p x j + u) y) = P (L p x j+u-a) y := by
  have h₁ : y ∈ Ico 0 (roof p z j) :=
    ⟨hy.1,hy.2.trans_le (by rw [roof]; linarith only [Z.below j])⟩
  have he := Z.along j 0 u _ ⟨le_rfl,(lt_of_le_of_lt hu.1 hu.2).trans_le hw⟩
    (by rw [zero_add]; exact ⟨hu.1,hu.2.trans_le hw⟩) h₁
  simp only [add_zero,zero_add] at he
  rw [← he,← H.add,show u + -a = -(a-u) by ring,
    Z.top j _ hy _ ⟨sub_pos.mpr hu.2,(sub_le_self _ hu.1).trans ha.2⟩]
  congr 1
  ring

theorem chart_west_high (j : Fin k) (ha : a ∈ Ioc 0 d) (hw : a ≤ x j)
    (hu : u ∈ Ico 0 a) (hy : y ∈ Ico (L p z j) (roof p z j)) :
    H.move (-a) (P (L p x j + u) y) = P (R p x j+u-a) (y-roof p z j) := by
  have h₁ : y-roof p z j ∈ Ico (R p z j) 0 :=
    ⟨by unfold roof; linarith only [hy.1],sub_neg.mpr hy.2⟩
  have hi : u ∈ Ico 0 (x j) := ⟨hu.1,hu.2.trans_le hw⟩
  have h₂ : y-roof p z j ∈ Ico (-roof p z j) 0 :=
    ⟨by linarith only [Z.above j,hy.1],h₁.2⟩
  have he := Z.bottom_along (i:=j) (s:=u) ⟨le_rfl,(lt_of_le_of_lt hu.1 hu.2).trans_le hw⟩
    (by rwa [zero_add]) h₂
  simp only [add_zero,zero_add] at he
  have ho := Z.over j u hi (y-roof p z j)
  rw [show roof p z j + (y-roof p z j) = y by ring] at ho
  rw [ho,← he,← H.add,show u + -a = -(a-u) by ring,
    Z.bottom j _ h₁ _ ⟨sub_pos.mpr hu.2,(sub_le_self _ hu.1).trans ha.2⟩]
  congr 1
  ring


theorem chart_shift_low (ha : a ∈ Icc 0 d) (hw : d ≤ x i)
    (hu : u ∈ Ico 0 (x i)) (hy : y ∈ Ico 0 (L p z i)) :
    H.move (-a) (P (L p x i+u) y) = P (L p x i+u-a) y := by
  rcases lt_or_ge u a with h|h
  · exact chart_west_low Z i ⟨hu.1.trans_lt h,ha.2⟩ (ha.2.trans hw) ⟨hu.1,h⟩ hy
  have ht : u + -a ∈ Ico 0 (x i) :=
    ⟨by linarith only [h],by linarith only [hu.2,ha.1]⟩
  rw [Z.along i _ _ _ hu ht ⟨hy.1,by rw [roof]; linarith only [hy.2,Z.below i]⟩]
  congr 1
  ring

theorem chart_shift_high (ha : a ∈ Icc 0 d) (hw : d ≤ x i)
    (hu : u ∈ Ico 0 (x i)) (hy : y ∈ Ico (L p z i) (roof p z i)) :
    H.move (-a) (P (L p x i+u) y) = P (R p x i+u-a) (y-roof p z i) := by
  rcases lt_or_ge u a with h|h
  · exact chart_west_high Z i ⟨hu.1.trans_lt h,ha.2⟩ (ha.2.trans hw) ⟨hu.1,h⟩ hy
  have ht : u + -a ∈ Ico 0 (x i) :=
    ⟨by linarith only [h],by linarith only [hu.2,ha.1]⟩
  rw [Z.along i _ _ _ hu ht ⟨(Z.above _).trans hy.1,hy.2⟩,
    ← show roof p z i + (y - roof p z i) = y by ring,Z.over _ _ ht]
  congr 1 <;> ring


end Fabric

end PMix.Fixed
