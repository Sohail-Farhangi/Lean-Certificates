module

public import PMix.FreeEstimate

/-! # Adapting the direction floor to a fixed initial integral height -/
@[expose] public section
noncomputable section
open Matrix Finset PMix.Wedge PMix.Tree
open scoped Matrix
namespace PMix.Window

variable {k : ℕ} {ι : Type*} [Fintype ι] {δ : ℝ} {A : ι → Square k} {h : Row k}

theorem total_ge [NeZero k] (hh : ∀ i, 1 ≤ h i) : 1 ≤ total h :=
  (hh 0).trans (single_le_sum (fun i _ ↦ zero_le_one.trans (hh i)) (mem_univ _))

structure Qualified (P : Dictionary ι) (A : ι → Square k) (h : Row k) (δ : ℝ) : Prop where
  rich : Rich A δ
  lattice : ∀ i, LatticeAction (A i)
  primitive : Primitive h
  dir : Direction δ h
  ge : 1 ≤ total h
  reset : ∀ i x, (∀ j, 0 ≤ x j) → Spread (x ᵥ* A i) δ
  estimate : FreeEstimate P A δ

theorem qualify (P : Dictionary ι) (ha : Rich A δ) (hg : ∀ i, LatticeAction (A i))
    (he : ∀ i a b, 1 ≤ A i a b) (hh : ∀ i, 1 ≤ h i) (hp : Primitive h) :
    ∃ ε, Qualified P A h ε := by
  have hk := ha.dim
  have : NeZero k := ⟨by omega⟩
  let M := total h + ∑ i, size (A i)
  have ht := total_ge hh
  have hs (i : ι) := (ha.adm i).nonneg.size_ge
  have hm : total h ≤ M := le_add_of_nonneg_right (sum_nonneg (fun i _ ↦ hs i))
  have hpos := (zero_lt_one.trans_le ht).trans_le hm
  have hle (i) : size (A i) ≤ M :=
    (single_le_sum (fun j _ ↦ hs j) (mem_univ i)).trans
      (le_add_of_nonneg_left (zero_le_one.trans ht))
  have hr (i : ι) (x : Row k) (hx : ∀ j, 0 ≤ x j) : Spread (x ᵥ* A i) M⁻¹ := by
    intro j
    rw [inv_mul_le_iff₀ hpos]
    apply ((ha.adm i).nonneg.upper hx).trans
    rw [mul_comm M]
    exact mul_le_mul (sum_le_sum (fun a _ ↦ le_mul_of_one_le_right (hx a) (he i a j)))
      (hle i) (hs i) ((ha.adm i).nonneg.vec hx j)
  have hu : M⁻¹ * (k:ℝ) ≤ 1 := by
    rw [inv_mul_le_iff₀ hpos,mul_one,← total_one]
    exact (sum_le_sum (fun i _ ↦ hh i)).trans hm
  have hd : Direction M⁻¹ h := by
    refine ⟨fun i ↦ zero_le_one.trans (hh i),zero_lt_one.trans_le ht,fun i ↦ le_trans ?_ (hh i)⟩
    rw [inv_mul_le_iff₀ hpos,mul_one]
    exact hm
  have ha' : Rich A M⁻¹ :=
    ⟨ha.even,hk,inv_pos.mpr hpos,hu,
     fun i ↦ ⟨(ha.adm i).nonneg,(ha.adm i).grows,(ha.adm i).unit,fun x hx _ ↦ hr i x hx⟩,
      ha.sep,ha.pres,ha.grows,ha.high⟩
  exact ⟨M⁻¹,ha',hg,hp,hd,ht,hr,free_estimate ha' hg P⟩

end PMix.Window
