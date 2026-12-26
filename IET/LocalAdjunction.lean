module

public import IET.LocalPresentation
public import Mathlib.Probability.Kernel.Disintegration.Unique

/-! # The actual adjoint data in split coordinates -/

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


def original (x : Ω) (n : ℕ) (ξ : Phase (ι → ℤ)) : Matrix ι ι ℂ :=
  Mass.normalized (matrix letter (twist ξ) (towerWords (words x) n))
    (layouts x n).w (state x).L.w (dilation x n)

open IET.Compress

theorem original_adjoint {ht : IntervalModel 0 1 Compress.uniform T} {f : Lp ℂ 2 Compress.uniform}
    (ho : Ordinary 0 1 T) (hl : Live ht.preserves f)
    (x : X T ι (vectorLaw ht f) m c N)
    {δ : ℝ} (hδ : 0 < δ) (hw : ∀ y : X T ι (vectorLaw ht f) m c N, ∀ i, δ ≤ (state y).L.w i) :
    Nonempty (Mass.AdjointData (law x) (original x)) := by
  obtain ⟨C,u,v,hu,he,hv⟩ := (state x).law.preimages ho hl (state x).minimal.pos
    (induced x) (induced_area x)
  have hratio (n : ℕ) (i j : ι) : δ * (state x).L.w i ≤ (layouts x n).w j := by
    refine le_trans ?_ (hw (shift^[n] x) j)
    exact mul_le_of_le_one_right hδ.le (by linarith [(state x).L.domain i])
  refine ⟨⟨fun n ξ => matrix letter (twist ξ) (towerWords (words x) n),
    fun n => (layouts x n).w, (state x).L.w, dilation x, δ, C, u, v,
    dilation_pos x,(state x).L.pos,hδ,hratio,hu,?_,hv,fun _ => .of_forall fun _ => rfl⟩⟩
  intro n
  rw [← induced_word]
  exact he n

variable [Fact (0 < c)]

theorem adjoint_at [MeasurableSpace Circle] (x : Ω)
    (hx : M.Ready x) (W : Clock.Witness (periods x) (law x))
    (hadj : Nonempty (Mass.AdjointData (law x) (original x))) :
    Nonempty (Mass.AdjointData ((M.kernel x).prod (Clock.uniform (Lattice t)))
      (fun n => Mass.slice (M.F n) x)) := by
  have hv : (M.frame x).Valid (law x) (periods x) := hx 0
  refine ⟨hadj.some.pull (hv.insert_preserving W) ?_⟩
  intro n
  exact .of_forall fun p => (hx.formula n p.1 p.2).trans (M.explicit_original n x p.1 p.2)

local instance : StandardBorelSpace Y := by
  let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric _
  infer_instance

theorem adjoints_ae [MeasurableSpace Circle] [BorelSpace Circle] [IsProbabilityMeasure σ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hd : Rajchman σ)
    (hg : ∀ᵐ x ∂μ, M.Ready x)
    (hadj : ∀ x : Ω, Nonempty (Mass.AdjointData (law x) (original x))) :
    ∀ᵐ x ∂(μ ⊗ₘ M.kernel).fst, Nonempty
      (Mass.AdjointData (((μ ⊗ₘ M.kernel).condKernel x).prod (Clock.uniform (Lattice t)))
        (fun n => Mass.slice (M.F n) x)) := by
  rw [Measure.fst_compProd]
  filter_upwards [hg, condKernel_compProd μ M.kernel] with x hx he
  rw [he]
  exact M.adjoint_at x hx (witness hd x).some (hadj x)

end IET.Chart.Dynamics.Mark
end
