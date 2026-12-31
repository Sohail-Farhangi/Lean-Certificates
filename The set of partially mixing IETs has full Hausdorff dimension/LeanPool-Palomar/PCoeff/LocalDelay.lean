module

public import PCoeff.LocalReverse

/-! # Testing from a finite incoming word before the sampled block -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed.LocalTest

open PMix.Tree PMix.Window Real Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {P : Dictionary ι}
  {E F : ℕ → List ι → Prop}

def delay (D : List ι → ℕ → List ι → Prop) (r n : ℕ) (w : List ι) : Prop :=
  let m := n / (r+1)
  n = r*m+m ∧ D (w.take (r*m)) m (w.drop (r*m))

variable {D : List ι → ℕ → List ι → Prop}

omit [Fintype ι] in
theorem delay_eq (D : List ι → ℕ → List ι → Prop) (r m : ℕ)
    (v w : List ι) (hv : v.length = r*m) :
    delay D r (r*m+m) (v++w) ↔ D v m w := by
  have he : (r*m+m) / (r+1) = m := by
    rw [← Nat.succ_mul,Nat.mul_div_cancel_left _ (by omega)]
  simp only [delay,he]
  simp only [← hv,List.take_left,List.drop_left,true_and]

theorem ev_shift (P : Dictionary ι) (b j n : ℕ) (f : List ι → ℝ) :
    P.iid.ev b n f = P.iid.ev j n f := by
  induction n generalizing b j f with
  | zero => rfl
  | succ n ih =>
    rw [Trials.ev,Trials.ev]
    exact sum_congr rfl fun i _ ↦ congrArg (P.free i * ·) (ih (b+1) (j+1) (fun v ↦ f (i::v)))

theorem delayed_bound (D : List ι → ℕ → List ι → Prop) (r m b : ℕ) {c : ℝ}
    (he : ∀ u : List ι, P.iid.ev u.length m (fun w ↦ flagOf (D u m w)) ≤ c) :
    P.iid.ev b (r*m+m) (fun w ↦ flagOf (delay D r (r*m+m) w)) ≤ c := by
  rw [Trials.split]
  apply le_trans _ (P.iid.const b (r*m) c).le
  apply Trials.mono
  intro u hu
  rw [ev_shift _ _ u.length]
  simp only [delay_eq D r m u _ hu]
  exact he u

end PMix.Fixed.LocalTest
