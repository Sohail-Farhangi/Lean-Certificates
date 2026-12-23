module
public import Witness.Energy
public import Witness.Pattern
/-! Pair tests on all non-boundary columns and on a selected stratum. -/
@[expose] public section
noncomputable section
namespace Witness.Random
open Finset Tower
variable {r : ℕ}

def indices (r d : ℕ) := Ico 1 (r-d)
def placement (w : Word r) : Offsets where
  e i := if i = 0 then 0 else (bit (read w i)).toNat
  small i := by
    split
    · decide
    · exact (show ∀ a : Bool, a.toNat ≤ 1 by decide) _
  first := by simp

def pairs (E : Offsets) (d : ℕ) (S : Finset ℕ) (a b : Bool) :=
  S.filter fun i => E.e i = a.toNat ∧ E.e (i+d) = b.toNat

theorem count (w : Word r) {d : ℕ} {S : Finset ℕ}
    (hs : S ⊆ indices r d) (a b : Bool) :
    total S (score r d a b) w =
      (pairs (placement w) d S a b).card - (S.card : ℝ)*(prob a*prob b) := by
  classical
  have he (i) (hi : i ∈ S) : score r d a b i w =
      (if (placement w).e i = a.toNat ∧ (placement w).e (i+d) = b.toNat then (1 : ℝ) else 0)
        - prob a*prob b := by
    have hp := (mem_Ico.mp (hs hi)).1
    have eq : ∀ a b : Bool, a.toNat = b.toNat ↔ a = b := by decide
    simp [placement,show i ≠ 0 by omega,score,test,eq]
  unfold total
  rw [sum_congr rfl he,sum_sub_distrib,← sum_filter]
  simp [pairs]

def Typical (E : Offsets) (r d : ℕ) (δ : ℝ) (S : Finset ℕ) : Prop :=
  ∀ a b, |((pairs E d S a b).card : ℝ) - S.card*(prob a*prob b)| < 2*δ*r

theorem typical {δ : ℝ} (hd : 0 < δ) (hr : 64 / δ^4 < (r : ℝ))
    (D : ℕ → Finset ℕ) (hs : ∀ d, D d ⊆ indices r d) :
    ∃ E : Offsets, ∀ d, 0 < d → d ≤ r →
      Typical E r d δ (indices r d) ∧ Typical E r d δ (D d) := by
  let A := fun d (t : Bool) => if t then D d else indices r d
  have ha (d) (t) : A d t ⊆ indices r d := by cases t <;> simp [A,hs]
  obtain ⟨w,hw⟩ := word_exists hd hr A (by
    intro d t i hi
    have h := (mem_Ico.mp (ha _ _ hi)).2
    omega)
  refine ⟨placement w,fun d h1 h2 => ?_⟩
  have he (t : Bool) : Typical (placement w) r d δ (A d t) := by
    intro a b
    rw [← count w (ha _ _)]
    have ht : total (A d t) (score r d a b) w =
        total (matching (A d t) d true) (score r d a b) w +
        total (matching (A d t) d false) (score r d a b) w := by
      unfold total matching
      simp only [decide_eq_true_eq,decide_eq_false_iff_not]
      rw [sum_filter_add_sum_filter_not]
    rw [ht]
    exact (abs_add_le _ _).trans_lt (by linarith [hw d h1 h2 t a b true,hw d h1 h2 t a b false])
  exact ⟨he false,he true⟩
end Witness.Random
