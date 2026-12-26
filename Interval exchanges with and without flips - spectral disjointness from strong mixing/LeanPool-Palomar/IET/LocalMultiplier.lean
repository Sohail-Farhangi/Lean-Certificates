module

public import IET.LocalFormula

/-! # Continuous models of the multiplier and period on each coordinate cell -/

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


def matrixModel (w : Tag ι N) (p : (Ω × Y) × H) : Matrix ι ι ℂ :=
  Mass.normalized (matrix ((M.E.move w.1).q ∘ letter) (twist (M.total p))
    (Output.letters w.2.2.steps)) (state (shift p.1.1)).L.w
      (state p.1.1).L.w (base p.1.1).a⁻¹

theorem model_eq (w : Tag ι N) (p : (Ω × Y) × H) (hp : p.1.1 ∈ M.cell w) :
    M.A p = M.matrixModel w p := by
  have hw : (arrow p.1.1).word = Output.letters w.2.2.steps := by
    rw [← hp.2.2]
    exact (edge p.1.1).word
  rw [A,hw,gains,frame,hp.1]
  rfl

theorem model_continuous (w : Tag ι N) (i j : ι) :
    Continuous (fun p => M.matrixModel w p i j) := by
  have ht : Continuous fun p : (Ω × Y) × H => (state (shift p.1.1)).L.w i :=
    (continuous_width i).comp (shift.continuous.comp continuous_fst.fst)
  have hu : Continuous fun p : (Ω × Y) × H => (state p.1.1).L.w j :=
    (continuous_width j).comp continuous_fst.fst
  have hb : Continuous fun p : (Ω × Y) × H => (base p.1.1).a⁻¹ :=
    (continuous_scale.comp continuous_fst.fst).inv₀ (fun p => (base p.1.1).pos.ne')
  have he := ht.div (hb.mul hu) (fun p =>
    (mul_pos (inv_pos.mpr (base p.1.1).pos) ((state p.1.1).L.pos j)).ne')
  exact (Complex.continuous_ofReal.comp he.sqrt).mul
    ((Local.continuous_row ((M.E.move w.1).q ∘ letter)
      (Output.letters w.2.2.steps i) 0 j).comp M.total_continuous)

def r (z : Ω × Y) := M.clock z.1

theorem period_model (w : Tag ι N) :
    ∃ b : Ω × Y → Lattice t →+ ℝ, (∀ v, Continuous (fun z => b z v)) ∧
      ∀ z : Ω × Y, z.1 ∈ M.cell w → M.r z = b z := by
  refine ⟨fun z => (M.E.move w.1).period (periods z.1),?_,?_⟩
  · exact fun v => (continuous_periods ((M.E.move w.1).l (inr M.E.e v))).comp continuous_fst
  intro z hz
  rw [r, clock, frame, hz.1]

variable [Fact (0 < c)]

def cells : Mass.Cells (Tag ι N) M.r M.S M.skew M.A where
  s w := Prod.fst ⁻¹' M.cell w
  meas w := measurable_fst (M.cells_measurable w)
  cover z := M.cells_cover z.1
  base _ := rfl
  inverse := M.inverse_cell
  matrix w := ⟨M.matrixModel w,M.model_continuous w,M.model_eq w⟩
  clock := M.period_model

local instance : Countable (Change ι) := countable_automorphisms

theorem measurable_A (i j : ι) : Measurable (fun p => M.A p i j) := by
  refine Mass.measurable_of_cells (fun w => measurable_fst.fst (M.cells_measurable w))
    (fun p => M.cells_cover p.1.1) ?_
  exact fun w => ⟨_, (M.model_continuous w i j).measurable,
    fun p hp => by rw [M.model_eq w p hp]⟩

theorem measurable_F (n : ℕ) (i j : ι) : Measurable (fun p => M.F n p i j) := by
  induction n generalizing i with
  | zero => exact measurable_const
  | succ n ih =>
    simp_rw [F_succ,Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun k _ =>
      ((M.measurable_A i k).comp (M.skew.measurable.iterate n)).mul (ih k)

end IET.Chart.Dynamics.Mark
end
