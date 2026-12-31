module

public import PCoeff.BoostMoment

/-! # Repeated blocks and an arbitrary remainder -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
open Matrix PMix.Window PMix.Tree PMix.Wedge Finset
open scoped Matrix
namespace PMix.Fixed.Boost

variable {k : ℕ} {δ ρ : ℝ} {ι η : Type*} [Fintype ι] [Fintype η]
  {A : ι → Square k} {D : η → Square k} (P : Dictionary ι) (Q : Dictionary η)
  (hp : 0 < ρ) (hl : ρ < 1)

open Real
def risk (P : Dictionary ι) (A : ι → Square k) (θ : ℝ) (j n : ℕ) (z : Flag k δ) :=
  P.iid.ev j n (fun w ↦ exp (-θ * increment (multiply A w) z))

theorem risk_add (h : Wide A δ) {θ a b : ℝ} {n m : ℕ}
    (hn : ∀ j (x : Flag k δ), risk P A θ j n x ≤ exp a)
    (hm : ∀ j (x : Flag k δ), risk P A θ j m x ≤ exp b) :
    ∀ j (x : Flag k δ), risk P A θ j (n+m) x ≤ exp (a+b) := by
  intro j x
  unfold risk
  rw [Trials.split,exp_add,mul_comm (exp a)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hn j x) (exp_pos b).le)
  unfold risk
  rw [← Trials.scale]
  apply Trials.mono
  intro v _
  have hv := Admissible.words h.adm v
  simp only [multiply_append,increment_mul hv (Admissible.words h.adm _),mul_add,
    exp_add,Trials.scale]
  rw [mul_comm (exp b)]
  exact mul_le_mul_of_nonneg_left (hm (j+n) (advance hv x)) (exp_pos _).le

end PMix.Fixed.Boost
