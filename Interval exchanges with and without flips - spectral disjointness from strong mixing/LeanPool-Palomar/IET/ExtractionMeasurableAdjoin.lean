module

public import IET.ExtractionMeasurableProduct

/-! # A uniform finite construction of the unital associative envelope -/

@[expose] public section
noncomputable section
namespace IET.Extraction

open Filter MeasureTheory Module IET.Flags

variable {X K A B M : Type*} [MeasurableSpace X] [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup M] [Module K M]
    {μ : Measure X} {S : X → X} {J : Regular X K}
    {s : X → K ≃+* K} {σ : K ≃+* K}

namespace Regular

variable {E : Type*} [Ring E] [Algebra K E]

def enlarge (U : Submodule K E) : Submodule K E :=
  U ⊔ product (LinearMap.mul K E) U U

def stages (U : Submodule K E) : ℕ → Submodule K E
  | 0 => U ⊔ (⊥ : Subalgebra K E).toSubmodule
  | n+1 => enlarge (stages U n)

theorem stages_le (U : Submodule K E) (n : ℕ) :
    stages U n ≤ (Algebra.adjoin K (U : Set E)).toSubmodule := by
  induction n with
  | zero =>
    apply sup_le
    · intro v hv
      exact Algebra.subset_adjoin hv
    · intro v hv
      exact (bot_le : (⊥ : Subalgebra K E) ≤ Algebra.adjoin K (U : Set E)) hv
  | succ n ih =>
    apply sup_le ih
    apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,v,hv,rfl⟩
    exact (Algebra.adjoin K (U : Set E)).mul_mem (ih hu) (ih hv)

theorem stages_fix (U : Submodule K E) (n : ℕ) (h : stages U n = stages U (n+1)) :
    stages U n = (Algebra.adjoin K (U : Set E)).toSubmodule := by
  have hm : Monotone (stages U) := monotone_nat_of_le_succ fun _ => le_sup_left
  have hi : U ⊔ (⊥ : Subalgebra K E).toSubmodule ≤ stages U n := hm (Nat.zero_le _)
  apply le_antisymm (stages_le U n)
  intro a ha
  change a ∈ Algebra.adjoin K (U : Set E) at ha
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact hi (Submodule.mem_sup_left ha)
  | algebraMap r => exact hi (Submodule.mem_sup_right ((⊥ : Subalgebra K E).algebraMap_mem r))
  | add a b _ _ ha hb => exact (stages U n).add_mem ha hb
  | mul a b _ _ ha hb =>
    rw [h]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨a,ha,b,hb,rfl⟩)

variable [FiniteDimensional K E]

theorem stages_final (U : Submodule K E) :
    stages U (finrank K E) = (Algebra.adjoin K (U : Set E)).toSubmodule := by
  let N := finrank K E
  have hm : Monotone (stages U) := monotone_nat_of_le_succ fun _ => le_sup_left
  by_cases h : ∃ i ≤ N, stages U i = stages U (i+1)
  · obtain ⟨i,hi,he⟩ := h
    exact le_antisymm (stages_le U _) (by rw [← stages_fix U i he]; exact hm hi)
  push Not at h
  have hlt (i : ℕ) (hi : i ≤ N+1) : i ≤ finrank K (stages U i) := by
    induction i with
    | zero => omega
    | succ i ih =>
      have h' := Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne (hm i.le_succ) (h i (by omega)))
      exact lt_of_le_of_lt (ih (by omega)) h'
  exact (Nat.not_succ_le_self N ((hlt _ le_rfl).trans (stages U _).finrank_le)).elim

theorem Good.adjoin {U : X → Submodule K E} (hu : J.Good U) :
    J.Good (fun x => (Algebra.adjoin K (U x : Set E)).toSubmodule) := by
  have hh (i : ℕ) : J.Good (fun x => stages (U x) i) := by
    induction i with
    | zero => exact hu.sup (J.constant_good _)
    | succ i ih => exact ih.sup (ih.product (LinearMap.mul K E) ih)
  simpa only [stages_final] using hh (finrank K E)

end Regular
end IET.Extraction
end
