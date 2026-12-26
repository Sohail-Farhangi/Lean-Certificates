module

public import IET.LocalEvent

/-! # Delta identity and strip for the measurable normalized representative -/

@[expose] public section
noncomputable section
namespace IET.Chart.Dynamics.Mark

open IET.Clock IET.Boundary IET.Prefix IET.Hierarchy Filter MeasureTheory Set Mixing ProbabilityTheory
open IET.QuotientLine
open scoped Topology Classical Matrix

variable {T : ℝ → ℝ} {ι : Type} [Fintype ι] {σ : Measure Frequency}
  {m c : ℝ} {N k a t : ℕ} {M : Mark T ι σ m c N k a t}

local notation "Ω" => X T ι σ m c N
local notation "Y" => Phase (Lattice a)
local notation "H" => Phase (Lattice t)

local instance (k : ℕ) : Countable (Multiplicative (Lattice k)) :=
  Multiplicative.ofAdd.surjective.countable

namespace Pairing

variable [Fact (0 < c)] {μ : Measure (X T ι σ m c N)} {L : ℝ}
variable (P : M.Pairing μ L)

local notation "Λ" => Clock.uniform (Lattice t)


omit [Fintype ι] in
theorem coeff_congr {J₁ J₂ : H → Matrix ι ι ℂ} (h : J₁ =ᵐ[Λ] J₂) :
    matrixCoeff Λ J₁ = matrixCoeff Λ J₂ := by
  ext v i j
  apply integral_congr_ae
  filter_upwards [h] with χ hχ
  simp only [hχ]

omit [Fintype ι] in
theorem strip_scalar (d : ℂ) (J : H → Matrix ι ι ℂ) (r : Lattice t →+ ℝ)
    (hs : ∀ v, matrixCoeff Λ J v ≠ 0 → |r v| ≤ L) :
    ∀ v, matrixCoeff Λ (fun χ => d • J χ) v ≠ 0 → |r v| ≤ L := by
  intro v hv
  apply hs v
  intro hz
  apply hv
  apply Matrix.ext
  intro i j
  have hij : coefficient Λ (fun χ => J χ i j) v = 0 := congrArg (fun B => B i j) hz
  change (∫ χ, d * J χ i j * wave (-v) χ ∂Λ) = 0
  simp only [mul_assoc, integral_const_mul]
  unfold coefficient at hij
  rw [hij,mul_zero]

set_option maxHeartbeats 600000 in
theorem fibres [IsProbabilityMeasure μ] (hr : ∀ᵐ x ∂μ, M.Ready x)
    (hb : ∀ x : Ω, Tendsto (dilation x) atTop atTop) :
    ∀ᵐ x ∂μ, ∀ᵐ z ∂(M.kernel x).restrict (P.event x),
      GoodFibre M.E.π (M.clock x) L (forwardLimit (M.gains x) (words x) (weights x)) Λ
        (twist (M.θ z)) (fun χ => P.J x (z,χ)) := by
  have hi : ∀ᵐ z ∂μ ⊗ₘ M.kernel, ∀ i j, Integrable (fun χ => P.G (z,χ) i j) Λ :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => (P.integrable i j).prod_right_ae
  have he := Measure.ae_ae_of_ae_prod P.clean_eq
  filter_upwards [hr,Measure.ae_ae_of_ae_compProd hi,Measure.ae_ae_of_ae_compProd he,
    Measure.ae_ae_of_ae_compProd P.strip,Measure.ae_ae_of_ae_compProd P.paired] with x hx hi he hs hp
  apply (ae_restrict_iff' (P.measurable_event x)).mpr
  filter_upwards [hi,he,hs,hp] with z hi he hs hp hz
  let B (χ : H) := P.G ((x,z),χ)
  let d := (P.mass (x,z))⁻¹
  have hJ : (fun χ => P.J x (z,χ)) =ᵐ[Λ] (fun χ => d • Mass.ungauge (weights x 0) (B χ)) := by
    filter_upwards [he] with χ hχ
    rw [J,weights_zero,hχ]
  refine ⟨fun a b => wave_add a b _,?_,?_,?_⟩
  · intro i j
    have hh := ((Mass.ungauge_integrable (weights x 0) B hi i j).const_mul d)
    exact hh.congr (hJ.symm.mono fun χ hχ => congrArg (fun D => D i j) hχ)
  · rw [coeff_congr hJ]
    exact strip_scalar d _ _ (Mass.ungauge_strip (weights x 0) B _ _ hs)
  · rw [coeff_congr hJ]
    exact hp hz (M.presentation x z hx (hb x))

end Pairing
end IET.Chart.Dynamics.Mark
end
