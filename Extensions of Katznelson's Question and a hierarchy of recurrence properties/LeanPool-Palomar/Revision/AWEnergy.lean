module
public import Revision.AWPairing
public import Revision.AWUltra

/-! An elementary Hilbert energy argument for iterated limits, with no completeness or separability requirement. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Weight Degree Clock
open scoped ComplexConjugate
namespace Walsh
variable {Z : Process} {M : Mean Key}

theorem gram_mid_self (a b : Field Z) :
    gram M (mid a b) (mid a b) = (gram M a a + gram M b b + 2 * gram M a b)/4 := by
  rw [gram_mid,gram_symm M a,gram_symm M b,gram_mid,gram_mid,gram_symm M b a]
  ring

theorem tighten (z : ℕ → Field Z) (x : Field Z) {δ η : ℝ} (he : 0 < η)
    (h : ∀ i, δ ≤ gram M (z i) x)
    (hh : ∀ᶠ i in along, ∀ᶠ j in along, gram M (z j) (z i) ≤ η) (n : ℕ) :
    ∀ L : Finset (Field Z), (∀ a ∈ L, ∀ᶠ j in along, gram M (z j) a ≤ η) →
    ∃ y : Field Z, δ ≤ gram M y x ∧ gram M y y ≤ η + ((2:ℝ)⁻¹)^n ∧
      (∀ᶠ j in along, gram M (z j) y ≤ η) ∧ ∀ a ∈ L, gram M y a ≤ η := by
  classical
  induction n with
  | zero =>
    intro L hL
    obtain ⟨i,hi,hi'⟩ := (hh.and (eventually_all_finset L |>.mpr hL)).exists
    refine ⟨z i,h i,?_,hi,hi'⟩
    rw [pow_zero]
    linarith [(abs_le.mp (gram_le M (z i) (z i))).2]
  | succ n ih =>
    intro L hL
    obtain ⟨u,hu,hu',hu'',huL⟩ := ih L hL
    obtain ⟨v,hv,hv',hv'',hvL⟩ := ih (insert u L) (by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact hu''
      exact hL _ ha)
    refine ⟨mid u v,?_,?_,?_,?_⟩
    · rw [gram_mid]; linarith
    · rw [gram_mid_self,gram_symm M u v,pow_succ]
      linarith [hvL u (Finset.mem_insert_self ..)]
    · filter_upwards [hu'',hv''] with j hj hj'
      rw [gram_symm,gram_mid,gram_symm M u,gram_symm M v]
      linarith
    intro a ha
    rw [gram_mid]
    linarith [huL _ ha,hvL _ (Finset.mem_insert_of_mem ha)]

theorem energy (z : ℕ → Field Z) (x : Field Z) {δ : ℝ} (hd : 0 < δ)
    (h : ∀ i, δ ≤ gram M (z i) x)
    (hh : ∀ η : ℝ, 0 < η → ∀ᶠ i in along, ∀ᶠ j in along, gram M (z j) (z i) ≤ η) :
    False := by
  let η := δ^2/2
  have he : 0 < η := by unfold η; positivity
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he (by norm_num : (2:ℝ)⁻¹ < 1)
  obtain ⟨y,hy,hy',_⟩ := tighten z x he h (hh η he) n ∅ (by simp)
  have ht := gram_test M y x hd
  unfold η at hn hy'
  nlinarith

end Walsh

end Katznelson.Lifting.Averaging
end
