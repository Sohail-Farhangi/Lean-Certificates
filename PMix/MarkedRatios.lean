module

public import PMix.CleanSection
public import PMix.RepeatedDetour
public import PMix.Chunk
public import PMix.RatioCriterion
public import Mathlib.Data.Fintype.Pigeonhole

/-! # Matrix rays in a grouped, unbordered first-return alphabet -/
@[expose] public section
noncomputable section
open Matrix
namespace PMix.Reversal.Marking
open PMix.Rauzy PMix.Wedge

variable {n d : ℕ} (P : Marking n)

abbrev Letter := Gaps (reversal n) P.A P.B

def baseLetter : P.Letter := ⟨[], .nil _, fun w _ _ _ ↦ Nat.zero_le w.length⟩

def matrix (i : P.Letter) := returnMatrix i

theorem unit_matrix (i : P.Letter) : IsUnit (P.matrix i) :=
  (segment_walk P.left P.right i.property.1).product_isUnit ℝ

abbrev grouped (d : ℕ) := chunk P.matrix d

theorem unit_grouped (i : Chunk P.Letter d) : IsUnit (P.grouped d i) :=
  unit_word P.unit_matrix _

theorem embed (hd : 0 < d) {E} (he : Walk (reversal n) E (reversal n)) :
    ∃ (r : Fin (d+1)), ∃ l, multiply (P.grouped d) l =
      product ℝ P.B * product ℝ E * product ℝ P.A * P.matrix P.baseLetter ^ r.val := by
  obtain ⟨w,hw⟩ := factor_marked P.left P.right P.len P.clean he
  obtain ⟨r,l,hl⟩ := block_pad P.matrix hd P.baseLetter w
  refine ⟨r,l,?_⟩
  rw [hl,show multiply P.matrix w = product ℝ (expand w) from (product_expand w).symm,
    hw,Rauzy.segment,product_append,product_append]

theorem ratios (hd : 0 < d) : Ratios (P.grouped d) (product ℝ P.B) := by
  intro i
  obtain ⟨s,hs,hw⟩ := loop_ray i
  have emb (m : ℕ) : ∃ r : Fin (d+1), ∃ l, multiply (P.grouped d) l =
      product ℝ P.B * (shear ℝ i (m * s) * topLoop ℝ n) * product ℝ P.A *
        P.matrix P.baseLetter ^ r.val := by
    obtain ⟨E,he,heq⟩ := hw m
    rw [← heq]
    exact P.embed hd he
  choose r l hl using emb
  obtain ⟨a,b,hab,hr⟩ := Finite.exists_ne_map_eq_of_infinite r
  refine ⟨a*s-b*s,l a,l b,sub_ne_zero.mpr (fun h ↦ hab (Nat.cast_injective
    (mul_right_cancel₀ hs h))),?_⟩
  let X := product ℝ P.B * shear ℝ i (a*s-b*s) * (product ℝ P.B)⁻¹
  have hb := (isUnit_iff_isUnit_det _).mp (P.right.product_isUnit ℝ)
  have he : multiply (P.grouped d) (l a) = X * multiply (P.grouped d) (l b) := by
    rw [hl,hl,hr]
    unfold X
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ (product ℝ P.B)⁻¹ (product ℝ P.B),
      Matrix.nonsing_inv_mul _ hb,Matrix.mul_one,Matrix.mul_assoc _ (shear ℝ i _) (shear ℝ i _),
      shear_add,sub_add_cancel]
  rw [he,Matrix.mul_assoc,Matrix.mul_nonsing_inv _
    ((isUnit_iff_isUnit_det _).mp (unit_word (P.unit_grouped (d := d)) (l b))),Matrix.mul_one]

end PMix.Reversal.Marking
