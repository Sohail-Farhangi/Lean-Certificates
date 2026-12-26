module

public import IET.LocalMark
public import IET.MassAdjoint

/-! # A compatible geometric hierarchy for every depth -/

@[expose] public section
noncomputable section
namespace IET.Chart.Dynamics

open IET.Clock IET.Boundary IET.Prefix IET.Hierarchy Filter MeasureTheory Set Mixing
open scoped Topology Classical Matrix ComplexConjugate

variable {T : ℝ → ℝ} {ι : Type} [Fintype ι] {σ : Measure Frequency}
  {m c : ℝ} {N : ℕ}

local notation "Ω" => X T ι σ m c N

def layouts (x : Ω) (n : ℕ) := (state (shift^[n] x)).L
def bases (x : Ω) (n : ℕ) := base (shift^[n] x)
def words (x : Ω) (n : ℕ) := (arrow (shift^[n] x)).word
def dilation (x : Ω) (n : ℕ) := (Induction.baseAt (bases x) n).a⁻¹
def weights (x : Ω) (n : ℕ) (i : ι) :=
  (Induction.baseAt (bases x) n).a * (layouts x n).w i

theorem depth_arrow (x : Ω) (n : ℕ) :
    ∃ I : Induction (layouts x n) (layouts x (n+1)) (bases x n),
      I.Balanced ∧ I.word = words x n := by
  unfold layouts
  rw [Function.iterate_succ_apply']
  exact ⟨arrow _,(edge _).balanced,rfl⟩

def stepAt (x : Ω) (n : ℕ) := (depth_arrow x n).choose

def induced (x : Ω) (n : ℕ) := Induction.iterate (stepAt x) n

theorem induced_word (x : Ω) (n : ℕ) : (induced x n).word = towerWords (words x) n := by
  have h : (fun j => (stepAt x j).word) = words x :=
    funext fun j => (depth_arrow x j).choose_spec.2
  rw [induced,Induction.iterate_word,h]

theorem induced_area (x : Ω) (n : ℕ) : (induced x n).Area :=
  Induction.iterate_area (stepAt x) (fun j => (depth_arrow x j).choose_spec.1) n

theorem depth_widths (x : Ω) : Widths (words x) (weights x) := by
  have h : (fun j => (stepAt x j).word) = words x :=
    funext fun j => (depth_arrow x j).choose_spec.2
  rw [← h]
  exact Induction.base_widths (stepAt x) (fun j => (depth_arrow x j).choose_spec.1)

theorem weights_pos (x : Ω) (n : ℕ) (i : ι) : 0 < weights x n i :=
  mul_pos (Induction.baseAt _ _).pos ((layouts x n).pos i)

theorem weights_zero (x : Ω) : weights x 0 = (state x).L.w := funext fun _ => one_mul _

theorem dilation_pos (x : Ω) (n : ℕ) : 0 < dilation x n :=
  inv_pos.mpr (Induction.baseAt _ _).pos

theorem dilation_weights (x : Ω) (n : ℕ) :
    (fun i => dilation x n * weights x n i) = (layouts x n).w :=
  funext fun _ => inv_mul_cancel_left₀ (Induction.baseAt (bases x) n).pos.ne' _

theorem dilation_succ (x : Ω) (n : ℕ) :
    dilation x (n+1) = dilation x n * (base (shift^[n] x)).a⁻¹ := by
  simp only [dilation,Induction.baseAt_inv,Finset.prod_range_succ,bases]

theorem dilation_grows (x : Ω) {δ : ℝ} (hd : 0 < δ)
    (hs : ∀ y : Ω, (base y).a ≤ 1-δ) : Tendsto (dilation x) atTop atTop := by
  have hδ := (base x).pos.trans_le (hs x)
  have h : 1 < (1-δ)⁻¹ := one_lt_inv₀ hδ |>.mpr (by linarith)
  refine tendsto_atTop_mono (fun n => ?_) (tendsto_pow_atTop_atTop_of_one_lt h)
  induction n with
  | zero => exact le_of_eq <| by simp [dilation,Induction.baseAt_inv]
  | succ n ih =>
    rw [pow_succ,dilation_succ]
    have hu := one_div_le_one_div_of_le (base (shift^[n] x)).pos (hs _)
    simp only [one_div] at hu
    exact mul_le_mul ih hu (by positivity) (dilation_pos x n).le

end IET.Chart.Dynamics
end
