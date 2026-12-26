module

public import IET.LocalMarkCells

/-! # The skew product in split lattice coordinates -/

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

set_option maxHeartbeats 700000 in
theorem act_measurable {U : Type*} [MeasurableSpace U]
    {e : Lattice k ≃+ Lattice a × Lattice t} (b : Block e)
    {z : U → Y} {χ : U → H} (hz : Measurable z) (hc : Measurable χ) :
    Measurable (fun v => b.act (z v) (χ v)) :=
  (b.bias.continuous.measurable.comp hz).mul ((pull_measurable b.time.toAddMonoidHom).comp hc)

variable [Fact (0 < c)]

set_option maxHeartbeats 850000 in
def skew : ((Ω × Y) × H) ≃ᵐ ((Ω × Y) × H) where
  toFun p := (M.S p.1,(M.transfer p.1.1).act p.1.2 p.2)
  invFun p := (M.S.symm p.1,(M.transfer (shift.symm p.1.1)).inv.act p.1.2 p.2)
  left_inv p := by
    apply Prod.ext
    · exact M.S.symm_apply_apply _
    change (M.transfer (shift.symm (shift p.1.1))).inv.act ((M.transfer p.1.1).twist p.1.2)
      ((M.transfer p.1.1).act p.1.2 p.2) = p.2
    rw [shift.symm_apply_apply]
    exact congrArg Prod.snd ((M.transfer p.1.1).undo _ _)
  right_inv p := by
    apply Prod.ext
    · exact M.S.apply_symm_apply _
    have h := (M.transfer (shift.symm p.1.1)).inv.undo p.1.2 p.2
    exact (Prod.mk.inj h).2
  measurable_toFun := (M.S.measurable.comp measurable_fst).prodMk
    (M.measurable_transfer _ measurable_fst.fst (fun b p => b.act p.1.2 p.2)
      (fun b => act_measurable b measurable_fst.snd measurable_snd))
  measurable_invFun := (M.S.symm.measurable.comp measurable_fst).prodMk
    (M.measurable_transfer _ (shift.symm.measurable.comp measurable_fst.fst)
      (fun b p => b.inv.act p.1.2 p.2)
      (fun b => act_measurable b.inv measurable_fst.snd measurable_snd))

set_option maxHeartbeats 550000 in
theorem skew_preserves {μ : Measure Ω} [IsProbabilityMeasure μ] (hμ : MeasurePreserving shift μ μ)
    (hg : ∀ᵐ x ∂μ, M.Good x) :
    MeasurePreserving M.skew ((μ ⊗ₘ M.kernel).prod (uniform (Lattice t)))
      ((μ ⊗ₘ M.kernel).prod (uniform (Lattice t))) :=
  skew_product_preserving (M.S_preserving hμ hg) M.skew.measurable (fun _ => rfl)
    (fun z => (M.transfer z.1).preserving z.2)

set_option maxHeartbeats 550000 in
theorem inverse_cell (w : Tag ι N) :
    ∃ U, Continuous U ∧ ∀ p, (M.S.symm p.1).1 ∈ M.cell w → M.skew.symm p = U p := by
  let b := (M.block w).inv
  refine ⟨fun p => ((shift.symm p.1.1,b.twist p.1.2),b.act p.1.2 p.2),?_,?_⟩
  · exact ((shift.symm.continuous.comp continuous_fst.fst).prodMk
      (b.twist.continuous.comp continuous_fst.snd)).prodMk
      (b.act_continuous.comp (continuous_fst.snd.prodMk continuous_snd))
  intro p hp
  change shift.symm p.1.1 ∈ M.cell w at hp
  let x := shift.symm p.1.1
  change ((x,(M.transfer x).inv.twist p.1.2),(M.transfer x).inv.act p.1.2 p.2) = _
  rw [M.transfer_on w x hp]

end IET.Chart.Dynamics.Mark
end
