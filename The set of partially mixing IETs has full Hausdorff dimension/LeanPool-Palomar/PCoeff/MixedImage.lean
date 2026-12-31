module

public import PCoeff.MixedStep

/-! # Reindexing the trials at arbitrary sites -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Mixed

open PMix.Tree PMix.Wedge Matrix
open scoped Matrix
variable {k : ℕ} {ι η : Type*} [Fintype ι] [Fintype η] {P : Trials ι} {A : ι → Square k} {δ : ℝ}


open Finset
open scoped Classical

def image (P : Trials ι) (g : ℕ → ι → η) : Trials η where
  prob j t := ∑ i, if g j i = t then P.prob j i else 0
  nonneg j t := sum_nonneg fun i _ ↦ by split; exact P.nonneg _ _; exact le_rfl
  sum j := by rw [sum_comm]; simp [P.sum]

def recode (g : ℕ → ι → η) (b : ℕ) : List ι → List η
  | [] => []
  | i::w => g b i :: recode g (b+1) w

theorem image_ev (P : Trials ι) (g : ℕ → ι → η) (j n : ℕ) (f : List η → ℝ) :
    (image P g).ev j n f = P.ev j n (fun w ↦ f (recode g j w)) := by
  induction n generalizing j f with
  | zero => rfl
  | succ n ih =>
    rw [Trials.ev,Trials.ev]
    simp only [show (image P g).prob = fun j t ↦
      ∑ i, if g j i = t then P.prob j i else 0 from rfl,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp only [sum_ite_eq,Finset.mem_univ,ite_true,ih,recode]

end PMix.Window.Mixed
