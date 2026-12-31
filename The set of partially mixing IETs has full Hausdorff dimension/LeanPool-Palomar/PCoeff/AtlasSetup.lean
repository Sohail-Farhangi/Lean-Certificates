module

public import PCoeff.LineageFit

/-! # Growth and a direction floor on the unreduced alphabet -/
@[expose] public section
noncomputable section
open Matrix Finset PMix.Wedge PMix.Tree
open scoped Matrix
open PMix.Window
namespace PMix.Lineage

variable {k : ℕ} {ι : Type*} [Fintype ι] {δ : ℝ} {A : ι → Square k} {h : Row k}


theorem setup (hk : 4 ≤ k) (he : ∀ i a b, 1 ≤ A i a b) (hw : ∀ i, IsUnit (A i))
    (hh : ∀ i, 1 ≤ h i) : ∃ ε, Growth A ε ∧ Direction ε h := by
  have : NeZero k := ⟨by omega⟩
  let M := total h + ∑ i, size (A i)
  have ht := total_ge hh
  have hm₁ (i) : Nonneg (A i) := fun a b ↦ zero_le_one.trans (he i a b)
  have hs (i : ι) := (hm₁ i).size_ge
  have hm : total h ≤ M := le_add_of_nonneg_right (sum_nonneg (fun i _ ↦ hs i))
  have hpos := (zero_lt_one.trans_le ht).trans_le hm
  have hle (i) : size (A i) ≤ M :=
    (single_le_sum (fun j _ ↦ hs j) (mem_univ i)).trans
      (le_add_of_nonneg_left (zero_le_one.trans ht))
  have hr (i : ι) (x : Row k) (hx : ∀ j, 0 ≤ x j) : Spread (x ᵥ* A i) M⁻¹ := by
    intro j
    rw [inv_mul_le_iff₀ hpos]
    apply ((hm₁ i).upper hx).trans
    rw [mul_comm M]
    exact mul_le_mul (sum_le_sum (fun a _ ↦ le_mul_of_one_le_right (hx a) (he i a j)))
      (hle i) (hs i) ((hm₁ i).vec hx j)
  have hd : Direction M⁻¹ h := by
    refine ⟨fun i ↦ zero_le_one.trans (hh i),zero_lt_one.trans_le ht,fun i ↦ le_trans ?_ (hh i)⟩
    rw [inv_mul_le_iff₀ hpos,mul_one]
    exact hm
  have hg (i j) : 2 ≤ total ((A i).row j) := by
    have hz := sum_le_sum (s:=univ) fun a _ ↦ he i j a
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hz
    exact le_trans (by exact_mod_cast (show 2 ≤ k by omega)) hz
  exact ⟨_,⟨inv_pos.mpr hpos,hk,fun i ↦ ⟨hm₁ i,fun j ↦ le_trans
    (by norm_num) (hg i j),hw i,fun x hx _ ↦ hr i x hx⟩,hg⟩,hd⟩

end PMix.Lineage
