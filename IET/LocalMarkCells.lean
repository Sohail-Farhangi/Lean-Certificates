module

public import IET.LocalMark

/-! # Coordinate cells, conditional twist laws and the twist shift -/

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

abbrev Change (ι : Type) := (ι → ℤ) ≃+ (ι → ℤ)
abbrev Tag (ι : Type) (N : ℕ) := Change ι × Change ι × Label ι N

local instance : Countable (Change ι) := countable_automorphisms

def cell (w : Tag ι N) := {x : Ω |
  M.B x = w.1 ∧ M.B (shift x) = w.2.1 ∧ label x = w.2.2}

def block (w : Tag ι N) := M.E.step w.1 w.2.1 w.2.2.D

theorem cells_cover (x : Ω) : ∃ w, x ∈ M.cell w :=
  ⟨(M.B x,M.B (shift x),label x),rfl,rfl,rfl⟩

theorem transfer_on (w : Tag ι N) (x : Ω) (hx : x ∈ M.cell w) :
    M.transfer x = M.block w := by
  rw [transfer,hx.1,hx.2.1,hx.2.2]
  rfl

variable [Fact (0 < c)]

theorem cells_measurable (w : Tag ι N) : MeasurableSet (M.cell w) :=
  (M.meas _).inter ((shift.measurable (M.meas _)).inter
    (continuous_label.measurable (measurableSet_singleton _)))

theorem measurable_transfer {V W : Type*} [MeasurableSpace V] [MeasurableSpace W]
    (x : V → Ω) (hx : Measurable x) (f : Block M.E.e → V → W)
    (hf : ∀ b, Measurable (f b)) : Measurable (fun v => f (M.transfer (x v)) v) := by
  refine Mass.measurable_of_cells (fun w => hx (M.cells_measurable w))
    (fun v => M.cells_cover (x v)) ?_
  exact fun w => ⟨_,hf (M.block w),fun v hv => by rw [M.transfer_on w _ hv]⟩

def kernel : Kernel Ω Y where
  toFun x := (M.frame x).twistLaw (law x)
  measurable' := by
    refine Mass.measurable_of_cells M.meas (fun x => ⟨_,rfl⟩) ?_
    intro B
    have hh : Measurable (fun x : Ω => (M.E.move B).twistLaw (law x)) :=
      (Measure.measurable_map _ (pull_measurable _)).comp
        ((Measure.measurable_map _ (pull_measurable _)).comp measurable_law)
    refine ⟨_,hh,fun x hx => ?_⟩
    change M.B x = B at hx
    rw [frame,hx]

instance : IsMarkovKernel M.kernel := ⟨fun x =>
  (show IsProbabilityMeasure ((M.frame x).twistLaw (law x)) from inferInstance)⟩

def S : (Ω × Y) ≃ᵐ (Ω × Y) where
  toFun p := (shift p.1,(M.transfer p.1).twistEquiv p.2)
  invFun p := (shift.symm p.1,(M.transfer (shift.symm p.1)).twistEquiv.symm p.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := (shift.measurable.comp measurable_fst).prodMk
    (M.measurable_transfer Prod.fst measurable_fst (fun b p => b.twistEquiv p.2)
      (fun b => b.twistEquiv.measurable.comp measurable_snd))
  measurable_invFun := (shift.symm.measurable.comp measurable_fst).prodMk
    (M.measurable_transfer _ (shift.symm.measurable.comp measurable_fst)
      (fun b p => b.twistEquiv.symm p.2) (fun b => b.twistEquiv.symm.measurable.comp measurable_snd))

theorem S_first (p : Ω × Y) : (M.S p).1 = shift p.1 := rfl

theorem S_preserving {μ : Measure Ω} [IsProbabilityMeasure μ] (hμ : MeasurePreserving shift μ μ)
    (hg : ∀ᵐ x ∂μ, M.Good x) :
    MeasurePreserving M.S (μ ⊗ₘ M.kernel) (μ ⊗ₘ M.kernel) := by
  apply skew_preserving hμ M.S.measurable M.S_first
  filter_upwards [hg, hμ.quasiMeasurePreserving.ae hg] with x hx hy
  exact M.transfer_twist x hx hy

end IET.Chart.Dynamics.Mark
end
