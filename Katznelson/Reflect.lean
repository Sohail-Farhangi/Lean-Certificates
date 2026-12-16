module
public import Katznelson.Noise

@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Function Multiplicative NilBohr NilBohr.NilSystems.Components

variable {G I : Type} [Group G] {A : I → G →* G}

/-- A nilpotent action cannot shrink the coset space, even if we
started only with endomorphisms. -/
theorem Dies.reflect (h : Dies A) (i : I) (H : Subgroup G)
    (hA : ∀ x ∈ H, A i x ∈ H) {x} (hx : A i x ∈ H) : x ∈ H := by
  obtain ⟨k,hk⟩ := h
  let d : ℕ → G := fun m => actionWord A (List.replicate m i) x
  have step (m : ℕ) : d (m+1) = A i (d m) * (d m)⁻¹ := by
    simp only [d,List.replicate_succ,actionWord]
  have hmem (m : ℕ) : A i (d m) ∈ H := by
    induction m with
    | zero => exact hx
    | succ m ih =>
      rw [step,map_mul,map_inv]
      exact H.mul_mem (hA _ ih) (H.inv_mem ih)
  have hh : d k ∈ H := by
    unfold d
    rw [hk _ (List.length_replicate ..)]
    exact H.one_mem
  change d 0 ∈ H
  clear hk
  induction k with
  | zero => exact hh
  | succ k ih =>
    apply ih
    rw [step] at hh
    simpa using H.mul_mem (H.inv_mem hh) (hmem k)

theorem Dies.onto (h : Dies A) (i : I) : Surjective (A i) := by
  intro x
  exact h.reflect i (A i).range (fun x _ => ⟨x,rfl⟩) ⟨x,rfl⟩

end Katznelson.Flag
end
