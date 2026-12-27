module
public import Revision.ZABunch

/-! Remove any chosen polynomial from a product. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Polynomial Degree
open Branch
variable {R : Type} [CommRing R] [Algebra ℝ R] {φ : State R}
namespace Drift
variable (F : Drift φ) {Y : Base φ} {p q r : Poly} {i j : ℕ}
variable {F} {d : ℕ} {Q W : Set Poly} {x y z : R}
theorem Bunch.finite (h : F.Bunch Y i Q z) : Q.Finite := by
  induction h with
  | base => exact Set.finite_empty
  | @add p _ _ _ _ _ _ ih => exact ih.insert p

theorem Bunch.distinct (h : F.Bunch Y i Q z) : Distinct (i+1) Q := by
  induction h with
  | base => simp [Distinct]
  | @add p Q _ _ _ hf _ ih =>
    rintro a ha b hb hn
    rcases Set.mem_insert_iff.mp ha with ea|ha'
    · subst a
      rcases Set.mem_insert_iff.mp hb with eb|hb'
      · exact eb.symm
      exact (hf _ hb' hn).elim
    rcases Set.mem_insert_iff.mp hb with eb|hb'
    · subst b; exact (hf _ ha' hn.symm).elim
    exact ih _ ha' _ hb' hn

theorem Bunch.empty (h : F.Bunch Y i ∅ z) : z ∈ Y.S := by
  generalize he : (∅ : Set Poly) = Q at h
  cases h with
  | base hb => exact hb
  | @add a T _ _ _ _ _ => exact (show (insert a T : Set Poly).Nonempty from ⟨a,Set.mem_insert _ _⟩).ne_empty he.symm |>.elim

theorem Bunch.extract (h : F.Bunch Y i Q z) (hp : p ∈ Q) :
    ∃ f w, F.Lit Y i p f ∧ F.Bunch Y i (Q \ {p}) w ∧ z = w*f := by
  induction h with
  | base => simp at hp
  | @add a T b c ha hf ht ih =>
    by_cases h : p = a
    · subst p
      have hn : a ∉ T := fun he => hf _ he (Branch.Near.refl _ _)
      exact ⟨b,c,ha,by rwa [show insert a T \ {a} = T by ext t; by_cases hh : t = a <;> simp [hh,hn]],mul_comm _ _⟩
    obtain ⟨f,w,hf',hw,he⟩ := ih ((Set.mem_insert_iff.mp hp).resolve_left h)
    refine ⟨f,b*w,hf',?_,by rw [he,mul_assoc]⟩
    rw [show insert a T \ {p} = insert a (T \ {p}) by ext t; by_cases hh : t = p <;> simp [hh,h]]
    exact Bunch.add ha (fun _ h' => hf _ h'.1) hw
end Drift

end Katznelson.Lifting.Averaging.ZeroMean
end
