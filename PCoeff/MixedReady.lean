module

public import PCoeff.MixedLift
public import PCoeff.MixedFreeEstimate

/-! # Adapting the direction floor to both free and enlarged alphabets -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Mixed

open PMix.Tree PMix.Wedge Matrix
open scoped Matrix
variable {k : ℕ} {ι η : Type*} [Fintype ι] [Fintype η] {P : Trials ι} {A : ι → Square k} {δ : ℝ}


open Finset

structure Ready (P : Trials ι) (A : ι → Square k) (h : Row k) (δ : ℝ) : Prop where
  rich : PMix.Lineage.Growth A δ
  lattice : ∀ i, LatticeAction (A i)
  primitive : Primitive h
  dir : Direction δ h
  ge : 1 ≤ total h
  estimate : Mixed.FreeEstimate P A δ

variable {h : Row k}
theorem qualify (D : Dictionary η) (g : η → ι) (ha : PMix.Lineage.Growth A δ)
    (hw : Wide (A ∘ g) δ) (hg : ∀ i, LatticeAction (A i))
    (he : ∀ i a b, 1 ≤ A i a b) (hh : ∀ i, 1 ≤ h i) (hp : Primitive h) :
    ∃ ε, Ready (image D.iid (fun _ ↦ g)) A h ε ∧ Active D (A ∘ g) ε := by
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
  have hp' := inv_pos.mpr hpos
  have ha' : PMix.Lineage.Growth A M⁻¹ :=
    ⟨hp',hk,fun i ↦ ⟨(ha.adm i).nonneg,(ha.adm i).grows,
      (ha.adm i).unit,fun x hx _ ↦ hr i x hx⟩,ha.grows⟩
  have hw' : Wide (A ∘ g) M⁻¹ :=
    ⟨hk,hp',hu,fun j ↦ ha'.adm (g j),hw.sep,hw.symp,hw.grows,hw.high⟩
  exact ⟨_,⟨ha',hg,hp,hd,ht,Mixed.free_estimate ha' hg _ (contract_map D g hw')⟩,
    hw',fun i ↦ hr (g i)⟩

end PMix.Window.Mixed
