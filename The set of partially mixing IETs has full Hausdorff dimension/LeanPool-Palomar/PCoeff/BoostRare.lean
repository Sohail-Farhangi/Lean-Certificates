module

public import PCoeff.BoostLengths
public import PCoeff.BoostReference
public import PMix.RareTest

/-! # Exponential rarity of slow transverse growth -/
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
open scoped Classical

theorem Fast.rare {T : ℝ} (h : Wide A δ) (ht : 0 < T) (hf : Fast A δ (8*T) P) :
    RareTest P (fun _ n w ↦ second (multiply A w) ≤ exp (n*T)) := by
  obtain ⟨x,b,hb⟩ := reference h
  obtain ⟨θ,C,hθ,hC⟩ := Fast.all_lengths P h (by positivity) hf
  refine ⟨exp (θ*b+C),θ*T,exp_pos _,mul_pos hθ ht,Eventually.of_forall ?_⟩
  intro n u
  have hs := mul_le_mul_of_nonneg_left (hC n u.length x) (exp_pos (θ*(b+n*T))).le
  rw [← exp_add] at hs
  rw [← exp_add,show θ*b+C + -(θ*T)*n = θ*(b+n*T)+(C-θ*(n*(8*T)/4)) by ring]
  apply le_trans _ hs
  unfold risk
  rw [← Trials.scale]
  apply Trials.mono
  intro w _
  unfold flagOf
  split
  · next he =>
      rw [← exp_add,one_le_exp_iff]
      linarith only [mul_le_mul_of_nonneg_left (hb w (n*T) he) hθ.le]
  · positivity

end PMix.Fixed.Boost
