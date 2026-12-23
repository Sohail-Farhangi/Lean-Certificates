module
public import Witness.Anti
public import Witness.AllCells
@[expose] public section
noncomputable section
namespace Witness
open Finset Filter

def smallBall (h : ℕ) (R : ℝ) : Finset (Word h) :=
  univ.filter fun x => |score univ x| ≤ R

theorem small_card (h : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ((smallBall h R).card : ℝ) ≤ (R+1) * ((width h).choose (width h / 2) : ℝ) := by
  let S := smallBall h R
  let A := S.image (fun x => (zeros x).card)
  have hA : (A.card : ℝ) ≤ R+1 := by
    apply short_card (N := Fintype.card (Cell h)) hR
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    rw [← total_sign]
    exact (mem_filter.mp hx).2
  have hle : S.card ≤ A.card * (width h).choose (width h / 2) := by
    let B := A.biUnion fun k => powersetCard k (univ : Finset (Cell h))
    have sub : S.card ≤ B.card := by
      apply card_le_card_of_injOn zeros _ zeros_injective.injOn
      intro x hx
      exact mem_biUnion.mpr ⟨_, mem_image_of_mem _ hx,
        mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
    refine sub.trans (card_biUnion_le.trans ?_)
    rw [← Nat.nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i _
    rw [card_powersetCard,card_univ,Fintype.card_fin]
    exact Nat.choose_le_middle _ _
  have hc : (S.card : ℝ) ≤ (A.card : ℝ) * ((width h).choose (width h / 2) : ℝ) :=
    by exact_mod_cast hle
  exact hc.trans (mul_le_mul_of_nonneg_right hA (by positivity))

theorem small_count (h : ℕ) {a : ℝ} (ha : 0 < a) (hh : 1 ≤ a*root h) :
    ((smallBall h (a*root h)).card : ℝ) ≤ 4*a * mass (Cell h) := by
  have hr := root_pos h
  calc
    _ ≤ _ := small_card h (mul_pos ha hr).le
    _ ≤ (2*a * root h) * ((width h).choose (width h / 2) : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 2*a * (root h * ((width h).choose (width h / 2) : ℝ)) := mul_assoc _ _ _
    _ ≤ _ := by
      have hh' := mul_le_mul_of_nonneg_left (middle_root h) (show (0:ℝ) ≤ 2*a by positivity)
      linarith

def sound (h : ℕ) (a H : ℝ) : Finset (Word h) :=
  univ \ (smallBall h (a*root h) ∪ badTree h H)

theorem sound_spec {h : ℕ} {a H : ℝ} {x : Word h} (hx : x ∈ sound h a H) :
    a*root h < |score univ x| ∧ Balanced H x := by
  obtain ⟨_,hh⟩ := mem_sdiff.mp hx
  refine ⟨lt_of_not_ge ?_,balanced_of_good fun e => hh (mem_union_right _ e)⟩
  exact fun e => hh (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩))
end Witness
