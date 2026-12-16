module
public import NilBohr.AlweissJoining

@[expose] public section
noncomputable section
namespace NilBohr.Alweiss
open Finset

open Set Function

variable {X : Type} [TopologicalSpace X]

/-- Removing a finite initial segment preserves the whole orbit
closure of a recurrent point. -/
theorem orbit_tail {T : X → X} (ht : Continuous T) {x y : X}
    (hx : x ∈ closure (range fun n : ℕ => T^[n+1] x))
    (hy : y ∈ closure (range fun n : ℕ => T^[n+1] x))
    (U : Set X) (ho : IsOpen U) (hu : y ∈ U) (k : ℕ) :
    ∃ n : ℕ, k ≤ n ∧ T^[n] x ∈ U := by
  have hrec (m : ℕ) : ∀ V : Set X, IsOpen V → x ∈ V → ∃ n : ℕ, m ≤ n ∧ T^[n] x ∈ V := by
    induction m with
    | zero => exact fun _ _ hv => ⟨0,le_rfl,hv⟩
    | succ m ih =>
      intro V hv hmem
      obtain ⟨_,he,r,rfl⟩ := mem_closure_iff.mp hx V hv hmem
      obtain ⟨n,hn,hn'⟩ := ih _ (hv.preimage (ht.iterate (r+1))) he
      exact ⟨r+1+n,by omega,by rw [iterate_add_apply]; exact hn'⟩
  obtain ⟨_,he,r,rfl⟩ := mem_closure_iff.mp hy U ho hu
  obtain ⟨n,hn,hn'⟩ := hrec k _ (ho.preimage (ht.iterate (r+1))) he
  exact ⟨r+1+n,by omega,by rw [iterate_add_apply]; exact hn'⟩

end NilBohr.Alweiss
end
