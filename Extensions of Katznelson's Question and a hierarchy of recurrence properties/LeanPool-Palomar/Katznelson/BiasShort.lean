module
public import Katznelson.BiasLength

/-! A short integer vector admits a padded signed word, with no choice of an ordering of the generators. -/
@[expose] public section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]
abbrev Symbol (I : Type) := Option (Bool × I)
def weight : Symbol I → (I → ℤ)
  | none => 0
  | some (b,i) => Pi.single i (if b then 1 else -1)
def read {L : ℕ} (u : Fin L → Symbol I) := ∑ j, weight (u j)

theorem short_word {v : I → ℤ} {L : ℕ} (h : length v ≤ L) :
    ∃ u : Fin L → Symbol I, read u = v := by
  induction L generalizing v with
  | zero =>
    have he : v = 0 := Classical.byContradiction (fun hv => (length_pos hv).not_ge h)
    exact ⟨fun _ => none,by simp [read,he]⟩
  | succ L ih =>
    by_cases hv : v = 0
    · exact ⟨fun _ => none,by simp [read,hv,weight]⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    change v i ≠ 0 at hi
    have := drop hi
    obtain ⟨u,hu⟩ := ih (v:=v - Pi.single i (v i).sign) (by omega)
    let b := decide (0 < v i)
    have he : (if b then 1 else -1 : ℤ) = (v i).sign := by
      simp only [b,decide_eq_true_eq]
      rcases lt_or_gt_of_ne hi with h'|h'
      · rw [Int.sign_eq_neg_one_of_neg h',ite_eq_right (by omega)]
      rw [Int.sign_eq_one_of_pos h',ite_eq_left h']
    refine ⟨Fin.cons (some (b,i)) u,?_⟩
    rw [read,Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    change weight (some (b,i)) + read u = v
    rw [hu,weight,he]
    abel

end Katznelson.Channels
end
