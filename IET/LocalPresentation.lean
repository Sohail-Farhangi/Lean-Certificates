module

public import IET.LocalMultiplier

/-! # Source presentations from actual charts

All fields are computed from the path. The only exceptional
paths that are discarded are those on which a lattice frame
does not belong to the common isomorphism class at some depth.
-/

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

variable [Fact (0 < c)]

def presentation (x : Ω) (z : Y) (hx : M.Ready x) (hb : Tendsto (dilation x) atTop atTop) :
    Mass.Presentation (Fin k) M.r M.S M.skew M.F (x,z) where
  g := M.gains x
  f := words x
  p := weights x
  π := M.E.π
  θ := M.θ z
  D n := (M.long x n).time
  ψ n := (M.long x n).bias z
  b := dilation x
  widths := depth_widths x
  pos := weights_pos x
  letters i := by
    change 0 < M.clock x _
    rw [M.clock_gain x (hx 0)]
    exact (state x).minimal.pos _
  injective := (show (M.frame x).Valid _ _ from hx 0).injective
  scale := dilation_pos x
  grows := hb
  clock n v := by
    change M.clock (M.S^[n] (x,z)).1 v = M.clock x _ / _
    rw [M.S_iterate,hx.period_long,mul_div_cancel_left₀ _ (dilation_pos x n).ne']
  phases n χ := M.skew_long n (x,z) χ
  realize n χ := (hx.formula n z χ).trans (M.explicit_split n x z χ)

theorem presentation_roofs (x : Ω) (z : Y) (hx : M.Ready x)
    (hb : Tendsto (dilation x) atTop atTop)
    {L : ℝ} (hL : ∀ y : Ω, ∀ i, (state y).r i ≤ L) :
    (M.presentation x z hx hb).Roofs L := by
  intro n i
  change M.clock x (M.E.π (gain (M.gains x) (towerWords (words x) n i))) ≤ dilation x n * L
  rw [hx.roof_long]
  exact mul_le_mul_of_nonneg_left (hL _ _) (dilation_pos x n).le

theorem presentations_ae {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hg : ∀ᵐ x ∂μ, M.Ready x) (hb : ∀ x : Ω, Tendsto (dilation x) atTop atTop)
    {L : ℝ} (hL : ∀ y : Ω, ∀ i, (state y).r i ≤ L) :
    ∀ᵐ z ∂μ ⊗ₘ M.kernel, ∃ P : Mass.Presentation (Fin k) M.r M.S M.skew M.F z, P.Roofs L := by
  have h : MeasurePreserving Prod.fst (μ ⊗ₘ M.kernel) μ := ⟨measurable_fst,Measure.fst_compProd _ _⟩
  filter_upwards [h.quasiMeasurePreserving.ae hg] with z hz
  exact ⟨_,M.presentation_roofs z.1 z.2 hz (hb z.1) hL⟩

end IET.Chart.Dynamics.Mark
end
