module
public import Revision.ESlice
public import Revision.ETrim

/-! The quantitative comparison for all nonempty patterns; no ergodicity assumption. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal


open Lifting MeasurableSpace
variable {Z : Process} {A B C : Set Z.Y}


theorem per_pattern (ha : MeasurableSet A) {m : ℕ} [NeZero m]
    (hb : MeasurableSet[remote Z A] B)
    {I : Finset ℤ} (hn : I.Nonempty)
    (h : spaced m I → Z.μ.real (block Z B I) ≤ m * Z.μ.real (block Z A I)) :
    let Y := tailSystem (Z:=Z) ha
    (clock m Y).μ.real (block (clock m Y) (slice m Y B) I) ≤ Z.μ.real (block Z A I) := by
  intro Y
  by_cases ht : (block (clock m Y) (slice m Y B) I).Nonempty
  · obtain ⟨z,hz⟩ := ht
    apply (measureReal_mono (clock_subset hz hn)).trans
    change (Y.μ.prod (uniform m)).real (block Y B I ×ˢ {z.2}) ≤ _
    rw [measureReal_prod_prod,uniform_single]
    have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    have hh : Y.μ.real (block Y B I) = Z.μ.real (block Z B I) :=
      tail_real ha (block_meas fun j _ => remote_shift hb j)
    rw [hh,← div_eq_mul_inv,div_le_iff₀ hm,mul_comm _ (m:ℝ)]
    exact h (clock_spaced hz)
  rw [Set.not_nonempty_iff_eq_empty.mp ht,measureReal_empty]
  exact measureReal_nonneg

theorem slice_positive (ha : MeasurableSet A) {m : ℕ} [NeZero m]
    (hb : MeasurableSet[remote Z A] B) (hp : 0 < Z.μ.real B) :
    let Y := tailSystem (Z:=Z) ha
    (clock m Y).Pos (slice m Y B) := by
  intro Y
  have he : MeasurableSet[Y.meas] B := hb
  refine ⟨he.prod (measurableSet_singleton 0),?_⟩
  apply pos_iff_ne_zero.mpr
  intro hz
  suffices hw : 0 < (clock m Y).μ.real (slice m Y B) by simp [measureReal_def,hz] at hw
  change 0 < (Y.μ.prod (uniform m)).real ((show Set Y.Y from B) ×ˢ {(0:ZMod m)})
  rw [measureReal_prod_prod,uniform_single]
  have hh : Y.μ.real B = Z.μ.real B := tail_real ha hb
  rw [hh]
  exact mul_pos hp (inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)))

end Katznelson.TailBound
end
