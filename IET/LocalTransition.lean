module

public import IET.LocalBoundary

/-! # Transport of the *restricted* conditional phase kernels -/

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


variable [IsProbabilityMeasure μ]

theorem event_next :
    ∀ᵐ x ∂μ, P.event x =ᵐ[M.kernel x] (M.transfer x).twistEquiv ⁻¹' P.event (shift x) := by
  filter_upwards [Measure.ae_ae_of_ae_compProd P.invariant] with x hx
  filter_upwards [hx] with z hz
  change (0 < (P.mass (x,z)).re) = (0 < (P.mass (M.S (x,z))).re)
  rw [hz]

theorem κ_next (hr : ∀ᵐ x ∂μ, M.Ready x) :
    ∀ᵐ x ∂μ, MeasurePreserving (M.phaseChange x) (P.κ x) (P.κ (shift x)) := by
  filter_upwards [P.event_next,hr] with x he hx
  have ht : MeasurePreserving (M.transfer x).twistEquiv (M.kernel x) (M.kernel (shift x)) :=
    M.transfer_twist x (hx 0) (hx 1)
  have hp : MeasurePreserving (M.transfer x).twistEquiv ((M.kernel x).restrict (P.event x))
      ((M.kernel (shift x)).restrict (P.event (shift x))) := by
    rw [Measure.restrict_congr_set he]
    exact ht.restrict_preimage_emb (M.transfer x).twistEquiv.measurableEmbedding _
  rw [P.κ_apply,P.κ_apply]
  exact hp.skew_product (g := (M.transfer x).act) (M.transfer x).act_continuous.measurable
    (.of_forall fun z => ((M.transfer x).preserving z).map_eq)

theorem joint_ae {p : (Ω × Y) × H → Prop}
    (h : ∀ᵐ z ∂(μ ⊗ₘ M.kernel).prod Λ, p z) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂P.κ x, p ((x,y.1),y.2) := by
  let K : Kernel Ω (Y × H) := M.kernel ⊗ₖ Kernel.const (Ω × Y) Λ
  have he (x : Ω) : K x = (M.kernel x).prod Λ := by
    ext s hs
    unfold K
    rw [Kernel.compProd_apply hs,Measure.prod_apply hs]
    rfl
  have hp : MeasurePreserving MeasurableEquiv.prodAssoc.symm (μ ⊗ₘ K)
      ((μ ⊗ₘ M.kernel).prod Λ) :=
    ⟨MeasurableEquiv.measurable _,by unfold K; rw [Measure.compProd_assoc,Measure.compProd_const]⟩
  have h' := Measure.ae_ae_of_ae_compProd (hp.quasiMeasurePreserving.ae h)
  filter_upwards [h'] with x hx
  rw [he] at hx
  exact ae_mono (P.κ_le x) hx

end Pairing
end IET.Chart.Dynamics.Mark
end
