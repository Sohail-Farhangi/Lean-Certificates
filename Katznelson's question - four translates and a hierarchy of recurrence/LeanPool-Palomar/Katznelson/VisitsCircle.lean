module
public import Katznelson.Cells
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.UrysohnsLemma

/-! Interpolate any finite list of prescribed values on pairwise
disjoint compact portions of the circle. -/
@[expose] public section
noncomputable section
namespace Katznelson.Spacer
open MeasureTheory Finset
open scoped ENNReal

open scoped Quaternion
theorem spin_path (u : Spin) : Nonempty (Path (1:Spin) u) := by
  have hr : 1 < Module.rank ℝ ℍ := by
    rw [← Module.finrank_eq_rank,Quaternion.finrank_eq_four]
    norm_num
  let : PathConnectedSpace Spin := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere hr 0 zero_le_one)
  exact ⟨PathConnectedSpace.somePath _ _⟩

variable {k : ℕ} (B : Fin k → Set Torus) (hB : ∀ i, IsClosed (B i))
  (hd : Pairwise (Function.onFun Disjoint B)) (v : Fin k → Spin)

include hB hd in
theorem piece (i : Fin k) : ∃ f : Torus → Spin, Continuous f ∧
    ∀ j, ∀ x ∈ B j, f x = if j = i then v i else 1 := by
  let A := ⋃ j : {j // j ≠ i}, B j.val
  have hA : IsClosed A := isClosed_iUnion_of_finite fun j => hB _
  have he : Disjoint A (B i) := by
    rw [Set.disjoint_left]
    intro x hx hi
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    exact Set.disjoint_left.mp (hd j.property) hj hi
  obtain ⟨φ,h₀,h₁,hu⟩ := exists_continuous_zero_one_of_isClosed hA (hB i) he
  obtain ⟨p⟩ := spin_path (v i)
  refine ⟨fun x => p ⟨φ x,hu x⟩,p.continuous.comp (φ.continuous.subtype_mk _),?_⟩
  intro j x hx
  change p ⟨φ x,hu x⟩ = _
  by_cases hj : j = i
  · subst j
    rw [ite_eq_left rfl,show (⟨φ x,hu x⟩ : unitInterval) = 1 from Subtype.ext (h₁ hx),p.target]
  have hx' : x ∈ A := Set.mem_iUnion.mpr ⟨⟨j,hj⟩,hx⟩
  rw [ite_eq_right hj,show (⟨φ x,hu x⟩ : unitInterval) = 0 from Subtype.ext (h₀ hx'),p.source]

include hB hd in
theorem interpolate : ∃ r : Torus → Spin, Continuous r ∧ ∀ i, ∀ x ∈ B i, r x = v i := by
  choose f hc hf using piece B hB hd v
  have aux (u : Finset (Fin k)) :
      ∃ r : Torus → Spin, Continuous r ∧
        ∀ i, ∀ x ∈ B i, r x = if i ∈ u then v i else 1 := by
    induction u using Finset.induction_on with
    | empty => exact ⟨fun _ => 1,continuous_const,by simp⟩
    | @insert i u hi ih =>
      obtain ⟨r,hr,he⟩ := ih
      refine ⟨fun x => f i x * r x,(hc i).mul hr,fun j x hx => ?_⟩
      change f i x * r x = _
      rw [hf i j x hx,he j x hx]
      by_cases h : j = i
      · subst j; simp [hi]
      simp [h]
  simpa using aux univ

end Katznelson.Spacer
end
