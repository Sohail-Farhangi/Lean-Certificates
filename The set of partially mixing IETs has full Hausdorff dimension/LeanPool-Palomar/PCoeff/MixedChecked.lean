module

public import PCoeff.MixedRead

/-! # A conditional sparse test for variable prescriptions -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Mixed

open PMix.Tree PMix.Wedge Matrix
open scoped Matrix
variable {k : ℕ} {ι η : Type*} [Fintype ι] [Fintype η] {P : Trials ι} {A : ι → Square k} {δ : ℝ}

variable (D : Dictionary ι) (g : ι → η) (S : ℕ → Option η) {M : η → Square k} {h : Row k}


open Real

def sparse (S : ℕ → Option η) (a : ℝ) (b n : ℕ) :=
  ((imposed (fun j ↦ S j ≠ none) b n).card:ℝ) ≤ a*n

def checked (g : ι → η) (S : ℕ → Option η) (a : ℝ)
    (E : List η → ℕ → List η → Prop) (u : List ι) (n : ℕ) (w : List ι) : Prop :=
  sparse S a u.length n ∧ E (recode (fill g S) 0 u) n (recode (fill g S) u.length w)

theorem checked_rare {a γ : ℝ} (E : List η → ℕ → List η → Prop) (hg : 0 < γ)
    (hr : ∀ᶠ n : ℕ in atTop, ∀ u : List ι, sparse S a u.length n →
      (run D g S).draw.ev u.length n (fun w ↦
        flagOf (E (recode (fill g S) 0 u) n w)) ≤ exp (-γ*n)) :
    RareTest D (checked g S a E) := by
  refine ⟨1,γ,one_pos,hg,?_⟩
  filter_upwards [hr] with n hn u
  rw [one_mul]
  by_cases he : sparse S a u.length n
  · simpa only [run,image_ev,checked,he,true_and] using hn u he
  simp only [checked,he,false_and,flagOf,ite_false,Trials.const]
  exact (exp_pos _).le

end PMix.Window.Mixed
