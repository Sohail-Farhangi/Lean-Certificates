module

public import PMix.OffShift
public import PMix.SeenTransport

/-! # One integer step disappears in the rescaled geometry -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



open PMix.Twist PMix.Sectors Period
open scoped Classical ComplexConjugate


open PMix.Twist.Hull
variable {J : ProbabilityMeasure Graph} {k : ℕ → ℕ} {f : Graph → ℝ} {F : ℕ → Graph → ℝ}

open PMix.Tower
variable {M : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure (Book (n+2))}

open PMix.Motion Stage
variable {j : ℕ} {i I K : Fin (n+2)} {r l : ℕ}

variable {L : ProbabilityMeasure Picture}
    {π : A.chain.Channel → ProbabilityMeasure (Book (n+2))}

set_option synthInstance.maxSize 4096

open PMix.Reversal.Strip
variable {M : Fin (n+2)} {s a s' a' : ℕ} {α β : ℝ} {E B B' : Set ℝ}

open Depth Screen


theorem unit_approach (v : A.SpectralView A.chain.channels u L b k π) :
    ∀ᵐ p ∂volume.restrict (domain u.val.1.1 u.val.1.2),
      Weak.Approaches (fun j ↦ actualFlow U ω (b j) 1) id p := by
  have hk : Tendsto (fun j ↦ (U.scaleAt ω (b j))⁻¹*((1:ℕ):ℝ)) atTop (𝓝 (0:ℝ)) := by
    simp only [Nat.cast_one,mul_one]
    exact (A.scale_top.comp v.high).inv_tendsto_atTop
  filter_upwards [A.flow_approach (k := fun _ ↦ 1) le_rfl hk v.state,
    ae_restrict_mem (domain_meas _ _)] with p hp hd
  unfold Weak.Approaches at *
  rw [flow,(A.Frame u).V.zero,A.on_read hd] at hp
  exact hp

theorem geom_approach (v : A.SpectralView A.chain.channels u L b k π) :
    ∀ᵐ q ∂(L.map Prod.fst : Measure Graph),
      Weak.Approaches (geomShift U ω ∘ b) id q := by
  have h := A.both v.state (A.picture_limit v.law)
  have ha := A.unit_approach v
  filter_upwards [h.fst.quasiMeasurePreserving.ae ha,h.snd.quasiMeasurePreserving.ae ha]
    with q h₁ h₂
  exact Weak.Approaches.pair (p := q) h₁ h₂

end Admitted
end PMix.Reversal.Atlas
