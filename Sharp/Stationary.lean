module

public import Sharp.Joint

/-! # Stationarity without a commutativity assumption -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory

namespace Sharp

variable {G : Type} [AddGroup G] {c : G → ℝ} {μ : Measure (G → ℝ)}

def shift (g : G) (x : G → ℝ) (h : G) := x (h+g)

theorem shift_measurable (g : G) : Measurable (shift g) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem Joint.stationary (hj : Joint c μ) (g : G) :
    MeasurePreserving (shift g) μ μ := by
  classical
  let P := fun I : Finset G => (finiteFamily c I : Measure (I → ℝ))
  have hμ : IsProjectiveLimit (α := fun _ => ℝ) μ P :=
    fun I => (hj (fun i : I => (i:G))).map_eq
  refine ⟨shift_measurable g, IsProjectiveLimit.unique (α := fun _ => ℝ) ?_ hμ⟩
  intro I
  rw [Measure.map_map I.measurable_restrict (shift_measurable g)]
  have h := (hj (fun i : I => (i:G)+g)).map_eq
  have e : covMat c (fun i : I => (i:G)+g) = covMat c (fun i : I => (i:G)) := by
    ext i j
    simp [add_sub_add_right_eq_sub]
  rw [e] at h
  exact h

def Joint.system (hj : Joint c μ) : Action G μ where
  T := shift
  zero x := by ext; simp [shift]
  add g h x := by ext; simp [shift,add_assoc]
  mp := hj.stationary

theorem Joint.coordinate (hj : Joint c μ) (hc : Covariance c) (g : G) :
    MeasurePreserving (fun x : G → ℝ => x g) μ (gaussianReal 0 1) := by
  let v := fun _ : Unit => g
  have h := (eval_law (hc.psd v) ()).comp (hj v)
  simp only [covMat_apply, sub_self, hc.norm, Real.toNNReal_one] at h
  exact h

end Sharp
