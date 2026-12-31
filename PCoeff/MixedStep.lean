module

public import PCoeff.MixedLaw
public import PCoeff.GroupingMoment

/-! # A contract for the independent free law -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Mixed

open PMix.Tree PMix.Wedge Matrix
open scoped Matrix
variable {k : ℕ} {ι η : Type*} [Fintype ι] [Fintype η] {P : Trials ι} {A : ι → Square k} {δ : ℝ}

theorem free_step (ha : Wide A δ) (P : Dictionary ι) :
    ∃ (m : ℕ) (θ q : ℝ), 0 < m ∧ 0 < θ ∧ 0 < q ∧ Mixed.FreeStep P.iid A δ m θ q := by
  obtain ⟨m,t,q,hm,ht,hq,hg⟩ := ha.negative P
  refine ⟨m,t,q,hm,ht,hq,?_⟩
  intro h z hh hz j
  have he (w) := cost_mul hh hz (Admissible.words ha.adm w) t
  simp only [he,Trials.scale]
  exact mul_le_mul_of_nonneg_left (hg j _) (hh.cost_nonneg _ _)


end PMix.Window.Mixed
