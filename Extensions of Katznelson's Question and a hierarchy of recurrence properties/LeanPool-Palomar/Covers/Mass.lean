module
public import Covers.Cloud

/-! Clopen splitting, evaluation and unit masses. -/
@[expose] public section
noncomputable section
namespace Katznelson.Belief
open Set Filter Topology Function TopologicalSpace Routing

namespace Law
variable {S : Set Profile}

abbrev mass (μ : Law S) := μ.val

theorem bound (μ : Law S) (D : Event) : μ.mass D ∈ Icc 0 1 := μ.property.1 _

theorem mass_top (μ : Law S) : μ.mass ⊤ = 1 := μ.property.2.1

theorem split (μ : Law S) (C D : Event) :
    μ.mass C = μ.mass (C ⊓ D) + μ.mass (C ⊓ Dᶜ) := μ.property.2.2.2 _ _

theorem le_left (μ : Law S) (C D : Event) : μ.mass (C ⊓ D) ≤ μ.mass C :=
  (le_add_of_nonneg_right (μ.bound (C ⊓ Dᶜ)).1).trans_eq (μ.split C D).symm

theorem le_right (μ : Law S) (C D : Event) : μ.mass (C ⊓ D) ≤ μ.mass D :=
  by rw [inf_comm]; exact μ.le_left _ _

theorem sum (μ : Law S) (C : Event) : μ.mass C + μ.mass Cᶜ = 1 := by
  simpa only [top_inf_eq,μ.mass_top] using (μ.split ⊤ C).symm

theorem eval (C : Event) : Continuous (fun μ : Law S => μ.mass C) :=
  (continuous_apply C).comp continuous_subtype_val

open Classical in
def hit (p : Profile) (C : Event) : ℝ := if p ∈ C then 1 else 0

theorem hit_yes {p : Profile} {C : Event} (h : p ∈ C) : hit p C = 1 := by
  simp only [hit,ite_eq_left h]

theorem hit_no {p : Profile} {C : Event} (h : p ∉ C) : hit p C = 0 := by
  simp only [hit,ite_eq_right h]

def point (p : S) : Law S :=
  ⟨hit p.val,by
    refine ⟨fun C => ?_,hit_yes (C:=⊤) trivial,fun C h =>
      hit_no (fun he => disjoint_left.mp h he p.property),fun C D => ?_⟩
    · unfold hit; split <;> simp
    by_cases h : p.val ∈ D
    · have h₁ : p.val ∈ C ⊓ D ↔ p.val ∈ C := and_iff_left h
      have h₂ : p.val ∉ C ⊓ Dᶜ := fun he => he.2 h
      rw [hit_no h₂, add_zero]
      unfold hit; split_ifs <;> tauto
    have h₁ : p.val ∉ C ⊓ D := fun he => h he.2
    have h₂ : p.val ∈ C ⊓ Dᶜ ↔ p.val ∈ C := and_iff_left h
    rw [hit_no h₁, zero_add]
    unfold hit; split_ifs <;> tauto⟩

end Law

end Katznelson.Belief
end
