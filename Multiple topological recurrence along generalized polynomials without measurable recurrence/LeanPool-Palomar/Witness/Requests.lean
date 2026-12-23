module
public import Witness.Bound
public import Witness.OpenReturns

/-! Countable scheduling. A request records finitely many shapes,
the palette size, and a positive reciprocal tolerance. -/
@[expose] public section
noncomputable section
namespace Witness
open Finset Filter

abbrev Request := Σ k : ℕ, (Fin k → Shape) × ℕ × ℕ

def Gives (D : Set ℕ) (R : Request) : Prop :=
  ∀ (P : ℕ) (f : Fin R.1 → Phase), (∀ i, (R.2.1 i).names (f i)) →
    ∀ c : ℤ → Fin R.2.2.1, ∃ h ∈ D, 0 < h ∧ ∃ y : ℤ,
      ∀ i, Handles (1/(R.2.2.2+1 : ℝ)) c y (P*h : ℕ) (f i)

theorem schedule {α : Type} [Countable α] [Nonempty α] :
    ∃ e : ℕ → α, ∀ x B, ∃ j > B, e j = x := by
  obtain ⟨f,hf⟩ := exists_surjective_nat α
  refine ⟨fun j => f j.unpair.1,?_⟩
  intro x B
  obtain ⟨n,rfl⟩ := hf x
  exact ⟨Nat.pair n (B+1),lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.right_le_pair _ _),
    by simp⟩

theorem one_request {k : ℕ} (q : Fin k → Time) (hq : ∀ i, Admissible (q i)) (r : ℕ) :
    ∃ R : Request, ∀ D, Gives D R → ∀ (P : ℕ) (c : ℤ → Fin r),
      ∃ h ∈ D, 0 < h ∧ ∃ y : ℤ, ∀ i, c (y + q i (P*h : ℕ)) = c y := by
  classical
  obtain ⟨A,hA,hcent,H,hH,ht,δ,hd,good⟩ := finite_candidates q hq
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hd
  let cast := fun (p : Time) (z : ℤ) => (p z : ℝ)
  let U := H ∪ cast '' A
  have hU : U.Finite := hH.union (hA.image _)
  have hf : ∀ f ∈ U, Centered f := by
    rintro f (h|⟨p,hp,rfl⟩)
    · exact ht f h
    · exact hcent p hp
  let _ := hU.fintype
  let e := Fintype.equivFin U
  let f := fun i => (e.symm i).val
  choose u hu using fun i => (hf (f i) (e.symm i).property).named
  refine ⟨⟨_,u,r,m⟩,?_⟩
  intro D hD P c
  obtain ⟨h,hh,hp,y,hc⟩ := hD P f hu c
  have all (F : Phase) (hF : F ∈ U) : Handles (1/(m+1 : ℝ)) c y (P*h : ℕ) F := by
    have hv := hc (e ⟨F,hF⟩)
    change Handles (1/(m+1 : ℝ)) c y (P*h : ℕ) (e.symm (e ⟨F,hF⟩)).val at hv
    rw [e.symm_apply_apply] at hv
    exact hv
  refine ⟨h,hh,hp,y,?_⟩
  intro i
  obtain ⟨p,hp,he⟩ := good (P*h : ℕ) (fun F hF => ((all F (.inl hF)).1.trans hm)) i
  exact (all (cast p) (.inr ⟨_,hp,rfl⟩)).2 _ (congrArg Int.cast he)

end Witness
