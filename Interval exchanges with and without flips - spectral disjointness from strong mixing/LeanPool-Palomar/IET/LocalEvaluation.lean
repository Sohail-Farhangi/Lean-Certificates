module

public import IET.LocalConclusion
public import IET.ClockEvaluation
public import IET.ClockLine

/-! # Polynomial evaluation and substitution on the split phase spaces -/

@[expose] public section
noncomputable section
namespace IET.Chart.Dynamics.Mark

open IET.Clock IET.Boundary IET.Prefix IET.Hierarchy Filter MeasureTheory Set Mixing ProbabilityTheory
open IET.QuotientLine
open scoped Topology Classical Matrix

variable {T : ℝ → ℝ} {ι : Type} [Fintype ι] {σ : Measure Frequency}
  {m c : ℝ} {N k a t : ℕ} (M : Mark T ι σ m c N k a t)

local notation "Ω" => X T ι σ m c N
local notation "Y" => Phase (Lattice a)
local notation "H" => Phase (Lattice t)

local instance (k : ℕ) : Countable (Multiplicative (Lattice k)) :=
  Multiplicative.ofAdd.surjective.countable


def evalA (y : Y × H) : Polys k →ₐ[ℂ] ℂ :=
  evaluation (coords (AddEquiv.refl _) (assemble M.E.e y))

def eval (y : Y × H) : Polys k →+* ℂ := (M.evalA y).toRingHom

def polys (x : Ω) : Polys k ≃+* Polys k :=
  AddMonoidAlgebra.mapDomainRingEquiv ℂ (M.transfer x).full

theorem monomial (y : Y × H) (v : Lattice k) :
    evalMonomial (coords (AddEquiv.refl _) (assemble M.E.e y)) (.ofAdd v) =
      wave v (assemble M.E.e y) := by
  rw [monomial_character (AddEquiv.refl _),character_coords]
  rfl

theorem eval_single (y : Y × H) (v : Lattice k) (d : ℂ) :
    M.evalA y (AddMonoidAlgebra.single v d) = d * wave v (assemble M.E.e y) := by
  rw [evalA,evaluation,AddMonoidAlgebra.lift_single,M.monomial]
  rfl

theorem measurable_eval (p : Polys k) : Measurable (fun y => M.evalA y p) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add]
    exact ha.add hb
  | single v d =>
    simp only [eval_single]
    exact measurable_const.mul ((wave v).continuous.measurable.comp (combine_measurable _ _))

theorem eval_split (y : Y × H) (v : Lattice k) :
    evalMonomial (coords (AddEquiv.refl _) (assemble M.E.e y)) (.ofAdd v) =
      twist (M.θ y.1) v * wave (M.E.π v) y.2 := by
  rw [M.monomial,assemble_wave]
  rfl

theorem eval_eq (y : Y × H) : M.evalA y = evaluate M.E.π (M.θ y.1) y.2 := by
  have he : evalMonomial (coords (AddEquiv.refl _) (assemble M.E.e y)) =
      phase M.E.π (M.θ y.1) y.2 := MonoidHom.ext fun x => M.eval_split y x.toAdd
  rw [evalA,evaluation,evaluate,he]

theorem eval_product (g : ι → Lattice k) (w : ι → List ι) (y : Y × H) :
    (polynomial g w).map (M.eval y) = product M.E.π (M.θ y.1) y.2 g w := by
  ext i j
  rw [eval,M.eval_eq]
  exact evaluate_polynomial _ _ _ _ _ i j

def phaseChange (x : Ω) : Y × H ≃ᵐ Y × H where
  toFun y := ((M.transfer x).twist y.1,(M.transfer x).act y.1 y.2)
  invFun y := ((M.transfer x).inv.twist y.1,(M.transfer x).inv.act y.1 y.2)
  measurable_toFun := ((M.transfer x).twist.continuous.measurable.comp measurable_fst).prodMk
    (M.transfer x).act_continuous.measurable
  measurable_invFun := ((M.transfer x).inv.twist.continuous.measurable.comp measurable_fst).prodMk
    (M.transfer x).inv.act_continuous.measurable
  left_inv y := (M.transfer x).undo y.1 y.2
  right_inv y := (M.transfer x).inv.undo y.1 y.2

theorem eval_polys (x : Ω) (y : Y × H) (p : Polys k) :
    M.eval y (M.polys x p) = M.eval (M.phaseChange x y) p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | single v d =>
    rw [polys,AddMonoidAlgebra.mapDomainRingEquiv_single]
    change M.evalA y (AddMonoidAlgebra.single _ _) =
      M.evalA ((M.transfer x).twist y.1,(M.transfer x).act y.1 y.2) _
    rw [M.eval_single,M.eval_single,Block.phases,Clock.wave_pull]
    rfl

end IET.Chart.Dynamics.Mark
end
