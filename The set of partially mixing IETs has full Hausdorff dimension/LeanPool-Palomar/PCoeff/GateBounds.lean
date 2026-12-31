module

public import PCoeff.GateTune
public import PCoeff.GateCompare

/-! # Shift of the frequency band across the entrance time -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Gate

open PMix.Tree PMix.Wedge Matrix Finset Real
open scoped Matrix Classical
variable {k : ℕ} {ι : Type*} {A : ι → Square k} {x y z v : Row k} {M : Square k}
  {B δ a t c : ℝ} {m n j d : ℕ}

variable {σ ζ η : ℝ} {L b e l : ℕ} (q : Tune k B δ σ c η ζ L)
  {h : Row k} {ω : ℕ → ι} {H : ℕ → Row k}
include q


theorem Tune.scales (hg : ∀ i, Admissible δ (A i)) (hs : ∀ i, Stretch B (A i))
    (hh : Direction δ h) (hb : ((e-b:ℕ):ℝ) ≤ ζ*m) (he : ((b-e:ℕ):ℝ) ≤ ζ*m)
    (ht : t ∈ band B (height A h ω b)) :
    ‖t • height A h ω e‖ ≤ exp (c*m) ∧
    1/(2*B) ≤ |t| * total (height A h ω e) * exp (σ/4*m) := by
  have hi : Direction δ (height A h ω e) := hh.image (Admissible.words hg _)
  have ho : Direction δ (height A h ω b) := hh.image (Admissible.words hg _)
  constructor
  · rw [norm_smul,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left (norm_total hi.nonneg) (abs_nonneg t)).trans
    apply (compare hg hs hh t e b).trans
    apply (mul_le_mul_of_nonneg_left (q.tol _ _ hb).1
      (mul_nonneg (abs_nonneg _) ho.pos.le)).trans
    exact mul_le_of_le_one_left (exp_pos _).le (by linarith only [ht.2])
  exact ht.1.trans ((compare hg hs hh t b e).trans
    (mul_le_mul_of_nonneg_left (q.tol _ _ he).2 (mul_nonneg (abs_nonneg _) hi.pos.le)))

end PMix.Window.Gate
