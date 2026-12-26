module

public import IET.LocalAction
public import IET.LocalNormalize

/-! # The actual normalized cocycle and its word products -/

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


def A (p : (Ω × Y) × H) : Matrix ι ι ℂ :=
  Mass.normalized (matrix (M.gains p.1.1) (twist (M.total p)) (arrow p.1.1).word)
    (state (shift p.1.1)).L.w (state p.1.1).L.w (base p.1.1).a⁻¹

def explicit (n : ℕ) (p : (Ω × Y) × H) : Matrix ι ι ℂ :=
  Mass.normalized (matrix (M.gains p.1.1) (twist (M.total p)) (towerWords (words p.1.1) n))
    (layouts p.1.1 n).w (state p.1.1).L.w (dilation p.1.1 n)

theorem explicit_zero (p : (Ω × Y) × H) : M.explicit 0 p = 1 := by
  have hd : dilation p.1.1 0 = 1 := by simp [dilation,Induction.baseAt_inv]
  rw [explicit,hd]
  exact Mass.normalized_identity (M.total p) (state p.1.1).L.pos

theorem explicit_split (n : ℕ) (x : Ω) (z : Y) (χ : H) :
    M.explicit n ((x,z),χ) =
      Mass.normalized (product M.E.π (M.θ z) χ (M.gains x) (towerWords (words x) n))
        (fun j => dilation x n * weights x n j) (weights x 0) (dilation x n) := by
  rw [weights_zero,dilation_weights,← Mass.split_matrix]
  rfl

theorem explicit_original (n : ℕ) (x : Ω) (z : Y) (χ : H) :
    M.explicit n ((x,z),χ) =
      Mass.normalized (matrix letter (twist ((M.frame x).insert (z,χ))) (towerWords (words x) n))
        (layouts x n).w (state x).L.w (dilation x n) := by
  rw [Gauge.insert,Function.comp_apply,Mass.matrix_comp]
  rfl

variable [Fact (0 < c)]

def F : ℕ → (Ω × Y) × H → Matrix ι ι ℂ
  | 0, _ => 1
  | n+1, p => M.A (M.skew^[n] p) * F n p

theorem F_zero (p : (Ω × Y) × H) : M.F 0 p = 1 := rfl

theorem F_succ (n : ℕ) (p : (Ω × Y) × H) :
    M.F (n+1) p = M.A (M.skew^[n] p) * M.F n p := rfl

variable {M}

theorem Ready.formula {x : Ω} (hx : M.Ready x) (n : ℕ) (z : Y) (χ : H) :
    M.F n ((x,z),χ) = M.explicit n ((x,z),χ) := by
  induction n with
  | zero => rw [F_zero, explicit_zero]
  | succ n ih =>
    let p : (Ω × Y) × H := ((x,z),χ)
    let u := (M.long x n).full.toAddMonoidHom
    have hprod : matrix (M.gains x) (twist (M.total p)) (towerWords (words x) (n+1)) =
        matrix (M.gains (shift^[n] x)) (twist (M.total (M.skew^[n] p))) (words x n) *
        matrix (M.gains x) (twist (M.total p)) (towerWords (words x) n) := by
      rw [long_total]
      exact transported_substitution (M.gains x) (M.gains (shift^[n] x)) u
        (twist (M.total p)) (fun i j => wave_add i j _)
        (towerWords (words x) n) (hx.gain_long n) (words x n)
    rw [F_succ, ih]
    change M.A (M.skew^[n] p) * M.explicit n p = M.explicit (n+1) p
    unfold A explicit
    rw [skew_base]
    dsimp only [p]
    dsimp only [p] at hprod
    rw [hprod, dilation_succ]
    have hl : layouts x (n+1) = (state (shift (shift^[n] x))).L := by
      rw [layouts,Function.iterate_succ_apply']
    rw [hl]
    exact (Mass.normalized_mul _ _ (state _).L.pos (layouts x n).pos (state _).L.pos
      (dilation_pos x n) (inv_pos.mpr (base _).pos)).symm

end IET.Chart.Dynamics.Mark
end
