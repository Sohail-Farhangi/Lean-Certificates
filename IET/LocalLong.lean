module

public import IET.LocalDepth

/-! # Long transport of full gains and time gains in common coordinates -/

@[expose] public section
noncomputable section
namespace IET.Chart.Dynamics.Mark

open IET.Clock IET.Boundary IET.Prefix IET.Hierarchy Filter MeasureTheory Set Mixing ProbabilityTheory
open scoped Topology Classical Matrix

variable {T : ℝ → ℝ} {ι : Type} [Fintype ι] {σ : Measure Frequency}
  {m c : ℝ} {N k a t : ℕ} (M : Mark T ι σ m c N k a t)

local notation "Ω" => X T ι σ m c N
local notation "Y" => Phase (Lattice a)
local notation "H" => Phase (Lattice t)

local instance (k : ℕ) : Countable (Multiplicative (Lattice k)) :=
  Multiplicative.ofAdd.surjective.countable

def long (x : Ω) : ℕ → Block M.E.e
  | 0 => Block.identity M.E.e
  | n+1 =>
    let A := long x n
    let B := M.transfer (shift^[n] x)
    ⟨B.full.trans A.full,B.time.trans A.time,fun v => by
      simp only [AddEquiv.trans_apply,A.triangular,B.triangular]⟩

def Ready (x : Ω) := ∀ n : ℕ, M.Good (shift^[n] x)

variable {M}

theorem Good.all_ae {μ : Measure Ω} (hμ : MeasurePreserving shift μ μ)
    (hg : ∀ᵐ x ∂μ, M.Good x) : ∀ᵐ x ∂μ, M.Ready x :=
  ae_all_iff.mpr fun j => (hμ.iterate j).quasiMeasurePreserving.ae hg

theorem Ready.arrow {x : Ω} (h : M.Ready x) (n : ℕ) (i : ι) :
    (M.transfer (shift^[n] x)).full (M.gains (shift (shift^[n] x)) i) =
      gain (M.gains (shift^[n] x)) (words x n i) := by
  have hh := h (n+1)
  rw [Function.iterate_succ_apply'] at hh
  change (M.transfer _).full ((M.frame _).q (letter i)) = _
  rw [M.transfer_gain _ (h n) hh,(edge _).coord]
  simp only [gain,map_list_sum,List.map_map]
  rfl

theorem Ready.gain_long {x : Ω} (h : M.Ready x) (n : ℕ) (i : ι) :
    (M.long x n).full (M.gains (shift^[n] x) i) =
      gain (M.gains x) (towerWords (words x) n i) := by
  induction n generalizing i with
  | zero => simp [long,Block.identity,towerWords,gain]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (M.long x n).full ((M.transfer (shift^[n] x)).full
      (M.gains (shift (shift^[n] x)) i)) = _
    rw [h.arrow,towerWords]
    induction words x n i with
    | nil => simp [gain]
    | cons a u ih' =>
      simp only [gain,List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,
        List.sum_append,map_add] at ih' ⊢
      rw [ih',ih]
      rfl

theorem Ready.period_long {x : Ω} (h : M.Ready x) (n : ℕ) (v : Lattice t) :
    M.clock x ((M.long x n).time v) = dilation x n * M.clock (shift^[n] x) v := by
  induction n generalizing v with
  | zero => simp [long,Block.identity,dilation,Induction.baseAt_inv]
  | succ n ih =>
    have hh := h (n+1)
    rw [Function.iterate_succ_apply'] at hh ⊢
    change M.clock x ((M.long x n).time ((M.transfer (shift^[n] x)).time v)) = _
    rw [ih,M.transfer_period _ (h n) hh,dilation_succ,mul_assoc]

theorem Ready.roof_long {x : Ω} (h : M.Ready x) (n : ℕ) (i : ι) :
    M.clock x (M.E.π (gain (M.gains x) (towerWords (words x) n i))) =
      dilation x n * (state (shift^[n] x)).r i := by
  rw [← h.gain_long n i, Gauge.π,Block.triangular,h.period_long]
  exact congrArg (_ * ·) (M.clock_gain _ (h n) i)

end IET.Chart.Dynamics.Mark
end
