module

public import NilBohr.CubePairs

/-!
# Integer and positive face parameters

An open test on finitely many vertices of a cube based at x can be
preserved while increasing any one parameter by an arbitrarily large
return time of x. This avoids any assumption about the direction of time
in results stated for the face group of an invertible minimal system.
-/

@[expose] public section

namespace NilBohr

open Set Function FiberRecurrence

variable {X : Type} [TopologicalSpace X]

/-- The nonempty vertices of a dynamical cube with integer face times. -/
def faceOrbit (T : X ≃ₜ X) (x : X) (n : ℕ) :
    Set ({s : Finset (Fin n) // s.Nonempty} → X) :=
  range fun w : Fin n → ℤ => fun s => (T ^ (∑ i ∈ s.val, w i)) x

/-- In each dimension the punctured constant cube at y is in the closure
of the face orbit of the constant cube at x. -/
def FacePair (T : X ≃ₜ X) (x y : X) : Prop :=
  ∀ n : ℕ, (fun _ => y) ∈ closure (faceOrbit T x n)

/-- Increase the parameters at all positions in a given finite set,
keeping a prescribed open condition on every nonempty vertex. -/
theorem positive_face_times (T : X ≃ₜ X) (hm : ForwardMinimal T)
    (x : X) (U : Set X) (ho : IsOpen U) {n : ℕ}
    (w : Fin n → ℤ) (hw : ∀ s : Finset (Fin n), s.Nonempty → (T ^ (∑ i ∈ s, w i)) x ∈ U)
    (A : Finset (Fin n)) :
    ∃ v : Fin n → ℤ, (∀ i ∈ A, 0 < v i) ∧
      ∀ s : Finset (Fin n), s.Nonempty → (T ^ (∑ i ∈ s, v i)) x ∈ U := by
  induction A using Finset.induction_on with
  | empty => exact ⟨w, by simp, hw⟩
  | @insert a A ha ih =>
    obtain ⟨v, hv, hv'⟩ := ih
    let V := ⋂ s : {s : Finset (Fin n) // s.Nonempty},
      (T ^ (∑ i ∈ s.val, v i)) ⁻¹' U
    have hV : IsOpen V :=
      isOpen_iInter_of_finite fun s => ho.preimage (T ^ (∑ i ∈ s.val, v i)).continuous
    have hx : x ∈ V := mem_iInter.mpr fun s => hv' s.val s.prop
    obtain ⟨m, hm', hmV⟩ := hm (T^[(v a).natAbs] x) V hV ⟨x, hx⟩
    rw [← iterate_add_apply] at hmV
    let r := m + (v a).natAbs
    let z : Fin n → ℤ := fun i => v i + if a = i then (r : ℤ) else 0
    refine ⟨z, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp only [z, r, ↓reduceIte]
        omega
      · have hne : a ≠ i := fun h => ha (h.symm ▸ hi)
        simpa [z, hne] using hv i hi
    · intro s hs
      simp only [z, Finset.sum_add_distrib, Finset.sum_ite_eq]
      by_cases ha' : a ∈ s
      · simp only [ha', ↓reduceIte]
        rw [← zpow_zpow_apply, FiberRecurrence.zpow_iterate]
        exact mem_iInter.mp hmV ⟨s, hs⟩
      · simpa [ha'] using hv' s hs

/-- Integer face-orbit closure suffices for positive finite sums. -/
theorem FacePair.finiteSumsTo {T : X ≃ₜ X} {x y : X}
    (h : FacePair T x y) (hm : ForwardMinimal T) : FiniteSumsTo T x y := by
  intro U ho hy n
  let W := ⋂ s : {s : Finset (Fin n) // s.Nonempty},
    (fun f : {s : Finset (Fin n) // s.Nonempty} → X => f s) ⁻¹' U
  have hW : IsOpen W := isOpen_iInter_of_finite fun s => ho.preimage (continuous_apply s)
  obtain ⟨_, hv, w, rfl⟩ := mem_closure_iff.mp (h n) W hW (mem_iInter.mpr fun _ => hy)
  obtain ⟨v, hv, hv'⟩ := positive_face_times T hm x _ ho w
    (fun s hs => mem_iInter.mp hv ⟨s, hs⟩) Finset.univ
  have hp (i) : 0 < v i := hv i (Finset.mem_univ _)
  refine ⟨fun i => (v i).toNat, fun i => by change 0 < (v i).toNat; have := hp i; omega, ?_⟩
  intro s hs
  rw [← FiberRecurrence.zpow_iterate, Nat.cast_sum]
  simpa only [Int.toNat_of_nonneg (hp _).le] using hv' s hs

end NilBohr
