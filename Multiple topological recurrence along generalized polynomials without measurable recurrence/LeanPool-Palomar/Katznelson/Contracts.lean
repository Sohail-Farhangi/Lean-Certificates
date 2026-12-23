module
public import Katznelson.Prism

/-! Local exactness from the controlled contraction. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {X : Type} {p : ℕ}

inductive Contracts (B : ℕ → List X → Prop) (k : ℕ) : (X → X) → Prop
  | done (c : X) (ok : ∀ r, (∀ y ∈ r, y = c) → B (k+1) r) : Contracts B k (fun _ => c)
  | step {u v : X → X}
      (next : ∀ l, B k l → ∀ r : List X,
        (∀ y ∈ r, ∃ x ∈ l, u x = y ∨ v x = y) → B (k+1) r)
      (tail : Contracts B k v) : Contracts B k u

theorem Contracts.exact {B : ℕ → List X → Prop} {k n : ℕ} {u : X → X}
    (h : Contracts B k u) (f : Co X p)
    (hf : ∀ l, B (k+1) l → l.length = n+1 → bd f l = 0) :
    ∃ g : Co X p, ∀ l, B k l → l.length = n → pull u f l = bd g l := by
  induction h with
  | done c ok =>
    refine ⟨pull (fun _ => c) (front c f),fun l _ hl => ?_⟩
    rw [bd_pull,pull,pull,← sub_eq_zero,← bd_cons]
    apply hf _ (ok _ ?_) (by simp [hl])
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · rfl
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    rfl
  | @step u v next _ ih =>
    obtain ⟨g,hg⟩ := ih
    refine ⟨g - prism u v f,fun l bl hl => ?_⟩
    have h := prism_identity u v f l
    rw [prism_zero u v _ _ (fun r hr e => hf r (next l bl r e) (by omega)), add_zero,
      hg l bl hl] at h
    rw [bd_sub,Pi.sub_apply,h,sub_sub_cancel]

end Katznelson.Hamming
end
