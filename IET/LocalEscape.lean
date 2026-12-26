module

public import IET.LocalField
public import IET.ExtractionModuloIterate

/-! # Expansion of the actual rational multiplier -/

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


theorem growth_ne (k : ℕ) (x : Ω) : growth k x ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (Polys k) (Scalars k))).mpr
    (Pairing.multiplier_ne x)

theorem fieldStep_growth (x : Ω) : M.fieldStep x (growth k x) = growth k x := by
  have h := (M.pulls x).monomial 0 (((base x).a⁻¹ : ℝ) : ℂ)
  rw [map_zero] at h
  exact h

theorem growth_product (x : Ω) (n : ℕ) :
    ‖∏ i ∈ Finset.range n, ((((base (shift^[i] x)).a⁻¹ : ℝ) : ℂ))‖ = dilation x n := by
  rw [norm_prod]
  have hx (i : ℕ) : ‖(((base (shift^[i] x)).a⁻¹ : ℝ) : ℂ)‖ = (base (shift^[i] x)).a⁻¹ :=
    Complex.norm_of_nonneg (inv_pos.mpr (base _).pos).le
  simp only [hx,dilation,Induction.baseAt_inv,bases]

theorem escaping (μ : Measure Ω) (hb : ∀ x : Ω, Tendsto (dilation x) atTop atTop) :
    Extraction.Escaping μ shift (algebraMap (Polys k) (Scalars k)) M.fieldStep (growth k) := by
  refine ⟨fun _ => 0,fun x => ((base x).a⁻¹ : ℝ),
    .of_forall (fun x => ⟨⟨_,M.pulls x⟩,rfl⟩), .of_forall (fun x => .inr ?_)⟩
  simp only [growth_product]
  exact hb x

end IET.Chart.Dynamics.Mark
end
