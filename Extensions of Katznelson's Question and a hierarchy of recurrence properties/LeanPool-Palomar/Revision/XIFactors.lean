module
public import Revision.XISplit

/-! The principal open set is defined by every boundary and every ordered diagonal. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I : Type} {i j : I} {f g : R} {w m : I → ℕ} {p q : M I}

variable [Fintype I]
theorem denom_ne (I : Type) [Fintype I] (hg : g ≠ 0) : denom g I ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  rintro (i | ⟨i,j⟩) _
  · exact atX_ne _ hg
  by_cases h : i = j
  · simp [divisor,h]
  simp [divisor,h,wall_ne h]

theorem atX_dvd (i : I) (g : R) : atX i g ∣ denom g I :=
  Finset.dvd_prod_of_mem (divisor g) (mem_univ (Sum.inl i))

theorem wall_dvd {i j : I} (h : i ≠ j) (g : R) : wall i j ∣ denom g I := by
  have e := Finset.dvd_prod_of_mem (divisor g) (mem_univ (Sum.inr (i,j)))
  simpa [divisor,h,denom] using e

theorem pure_dvd (I : Type) [Fintype I] (hg : g ≠ 0) :
    purePoly (fun _ : I => g) ∣ denom g I := by
  exact Fintype.prod_dvd_of_isRelPrime (fun _ _ h => coordinate_coprime hg h)
    (fun i => atX_dvd i g)


end Katznelson.Substitutions
end
