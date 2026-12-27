module
public import Revision.XWDry
public import Revision.XWRange

/-! One modulus suffices for any finite collection of the divisibility constraints. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Phase
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory

theorem common {I : Type} {F : Set I} (hf : F.Finite) (Q : I → ℕ → Prop)
    (h : ∀ i ∈ F, ∃ m : ℕ, 0 < m ∧ ∀ r, m ∣ r → Q i r) :
    ∃ m : ℕ, 0 < m ∧ ∀ i ∈ F, ∀ r, m ∣ r → Q i r := by
  induction F, hf using Set.Finite.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert x F _ _ ih =>
    obtain ⟨b,hb,hx⟩ := h x (by simp)
    obtain ⟨a,ha,hF⟩ := ih (fun i hi => h i (Set.mem_insert_of_mem _ hi))
    refine ⟨a*b,mul_pos ha hb,fun i hi r hr => ?_⟩
    rcases hi with rfl|hi
    · exact hx r ((dvd_mul_left _ _).trans hr)
    exact hF i hi r ((dvd_mul_right _ _).trans hr)

theorem finite_mod {A : Type} [AddCommGroup A] [AddGroup.FG A] {F : Set A} (hf : F.Finite) :
    ∃ m : ℕ, 0 < m ∧ ∀ x ∈ F, ∀ y : A, m • y = x → x = 0 := by
  obtain ⟨m,hm,hh⟩ := common hf (fun x r => ∀ y, r • y = x → x = 0) (by
    intro x _
    by_cases hx : x = 0
    · exact ⟨1,one_pos,fun _ _ _ _ => hx⟩
    have hh := mt (indivisible x) hx
    push Not at hh
    obtain ⟨m,hm,hh⟩ := hh
    refine ⟨m,hm,?_⟩
    rintro _ ⟨k,rfl⟩ y hy
    exact False.elim (hh (k • y) (by rwa [← mul_smul])))
  exact ⟨m,hm,fun x hx => hh x hx m dvd_rfl⟩


end Katznelson.Lifting.Averaging.Phase
end
