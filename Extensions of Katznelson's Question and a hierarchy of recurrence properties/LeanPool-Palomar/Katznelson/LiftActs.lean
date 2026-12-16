module
public import Katznelson.InvariantLine

@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Function Multiplicative NilBohr NilBohr.NilSystems.Components

open Subgroup
variable {I G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [T2Space G] [ConnectedSpace G] [Group.IsNilpotent H]

/-- All sufficiently long iterated commutators are trivial downstairs.
The identity lifts uniquely on the connected covering group. -/
theorem lifted_dies (p : G →* H) (hp : IsLocalHomeomorph p) (A : I → G →* G)
    (hc : ∀ i, Continuous (A i)) (g : I → H)
    (he : ∀ i x, p (A i x) = g i * p x * (g i)⁻¹) : Dies A := by
  obtain ⟨k,hk⟩ := nilpotent_iff_lowerCentralSeries.mp (inferInstance : Group.IsNilpotent H)
  have hh (w : List I) (x : G) :
      p (actionWord A w x) ∈ (⊤ : Subgroup H).lowerCentralSeries w.length := by
    induction w with
    | nil => exact mem_top _
    | cons i w ih =>
      rw [List.length_cons,lowerCentralSeries_succ,commutator_comm,actionWord,map_mul,
        map_inv,he]
      exact commutator_mem_commutator (mem_top _) ih
  refine ⟨k,?_⟩
  intro w hw
  have h₀ : actionWord A w 1 = 1 := by
    clear hw
    induction w <;> simp_all only [actionWord,map_one,inv_one,mul_one]
  have ha : Continuous (actionWord A w) := by
    clear hw h₀
    induction w with
    | nil => exact continuous_id
    | cons i w ih => exact ((hc i).comp ih).mul ih.inv
  have h : p ∘ actionWord A w = p ∘ (fun _ : G => 1) := by
    funext x
    have := hh w x
    rw [hw,hk,mem_bot] at this
    exact this.trans (map_one p).symm
  exact congrFun ((T2Space.isSeparatedMap p).eq_of_comp_eq hp.isLocallyInjective
    ha continuous_const h 1 h₀)

end Katznelson.Flag
end
