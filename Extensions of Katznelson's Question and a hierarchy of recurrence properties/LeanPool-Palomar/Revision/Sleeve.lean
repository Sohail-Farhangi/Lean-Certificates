module
public import Revision.Loop
public import Katznelson.Angles

/-! A continuous sampler on the cylinder, constant at its bottom. -/
@[expose] public section
noncomputable section
namespace Katznelson.Sampler
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory


variable {k : ℕ} (B : Fin k → Set (Time × Torus)) (hB : ∀ i, IsClosed (B i))
  (hd : Pairwise (Function.onFun Disjoint B)) (v : Fin k → Spin)
  (ht : ∀ i, ∀ x ∈ B i, x.1 = 1)

include hB hd ht in
theorem piece (i : Fin k) : ∃ f : (Time × Torus) → Spin, Continuous f ∧ (∀ u, f (0,u) = 1) ∧
    ∀ j, ∀ x ∈ B j, f x = if j = i then v i else 1 := by
  let A := {x : Time × Torus | x.1 = 0} ∪ ⋃ j : {j // j ≠ i}, B j.val
  have hA : IsClosed A := (isClosed_eq continuous_fst continuous_const).union <| isClosed_iUnion_of_finite fun j => hB _
  have he : Disjoint A (B i) := by
    rw [Set.disjoint_left]
    intro x hx hi
    rcases hx with hx | hx
    · exact zero_ne_one ((show x.1 = 0 from hx).symm.trans (ht i x hi))
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    exact Set.disjoint_left.mp (hd j.property) hj hi
  obtain ⟨φ,h₀,h₁,hu⟩ := exists_continuous_zero_one_of_isClosed hA (hB i) he
  obtain ⟨p⟩ := Spacer.spin_path (v i)
  refine ⟨fun x => p ⟨φ x,hu x⟩,p.continuous.comp (φ.continuous.subtype_mk _),?_,?_⟩
  · intro t
    exact (congrArg p (show (⟨φ (0,t),hu (0,t)⟩ : unitInterval) = 0 from
      Subtype.ext (h₀ (Or.inl rfl)))).trans p.source
  intro j x hx
  change p ⟨φ x,hu x⟩ = _
  by_cases hj : j = i
  · subst j
    rw [ite_eq_left rfl,show (⟨φ x,hu x⟩ : unitInterval) = 1 from Subtype.ext (h₁ hx),p.target]
  have hx' : x ∈ A := Or.inr <| Set.mem_iUnion.mpr ⟨⟨j,hj⟩,hx⟩
  rw [ite_eq_right hj,show (⟨φ x,hu x⟩ : unitInterval) = 0 from Subtype.ext (h₀ hx'),p.source]

include hB hd ht in
theorem interpolate : ∃ r : (Time × Torus) → Spin, Continuous r ∧ (∀ u, r (0,u) = 1) ∧ ∀ i, ∀ x ∈ B i, r x = v i := by
  choose f hc hbase hf using piece B hB hd v ht
  have aux (u : Finset (Fin k)) :
      ∃ r : (Time × Torus) → Spin, Continuous r ∧ (∀ u, r (0,u) = 1) ∧
        ∀ i, ∀ x ∈ B i, r x = if i ∈ u then v i else 1 := by
    induction u using Finset.induction_on with
    | empty => exact ⟨fun _ => 1,continuous_const,by simp,by simp⟩
    | @insert i u hi ih =>
      obtain ⟨r,hr,hr0,he⟩ := ih
      refine ⟨fun x => f i x * r x,(hc i).mul hr,by simp [hbase,hr0],fun j x hx => ?_⟩
      change f i x * r x = _
      rw [hf i j x hx,he j x hx]
      by_cases h : j = i
      · subst j; simp [hi]
      simp [h]
  simpa using aux univ

end Katznelson.Sampler
end
