module
public import Revision.XKCubes

/-! Boolean polynomials spanned by indicators of upper faces. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression

variable {I : Type} [DecidableEq I] {m n : ℕ} {f g : Finset I → ℤ}

def bit (A : Finset I) (k : ℤ) (U : Finset I) := if A ⊆ U then k else 0

inductive Shape (m : ℕ) : (Finset I → ℤ) → Prop
  | face (A : Finset I) (k : ℤ) (h : A.card ≤ m) : Shape m (bit A k)
  | add {f g : Finset I → ℤ} (hf : Shape m f) (hg : Shape m g) : Shape m (f+g)

theorem Shape.mono (h : m ≤ n) (hf : Shape m f) : Shape n f := by
  induction hf with
  | face A k hk => exact .face A k (hk.trans h)
  | add _ _ ih ig => exact ih.add ig

theorem Shape.mul (hf : Shape m f) (hg : Shape n g) : Shape (m+n) (f*g) := by
  induction hf with
  | add _ _ ih ig => rw [add_mul]; exact ih.add ig
  | face A k ha =>
    induction hg with
    | add _ _ ih ig => rw [mul_add]; exact ih.add ig
    | face B l hb =>
      have he : bit A k * bit B l = bit (A ∪ B) (k*l) := by
        funext U
        by_cases h : A ⊆ U <;> by_cases h' : B ⊆ U <;>
          simp [Pi.mul_apply,bit,Finset.union_subset_iff,h,h']
      rw [he]
      exact .face _ _ ((Finset.card_union_le _ _).trans (Nat.add_le_add ha hb))

theorem Shape.constant (m : ℕ) (c : ℤ) : Shape m (fun _ : Finset I => c) := by
  have h : (fun _ : Finset I => c) = bit ∅ c := by funext; simp [bit]
  rw [h]
  exact .face _ _ (Nat.zero_le _)


end Katznelson.RightGroup
end
