module

public import PMix.DepthSupply

/-! # An effective displacement estimate between two depths -/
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

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096


namespace Depth
variable (z : Depth U ω)

open PMix.Isolation
variable {t L ε k R a : ℝ} {i j : ℕ}

def test (i : ℕ) := z.lower A i ⁻¹' A.target (z.state i) 0

theorem available (hl : 0 < L) :
    ∃ a k : ℝ, 0 < a ∧ 0 < k ∧ ∀ (i : ℕ) (γ : ℝ), 0 < γ → ∀ᶠ b in atTop,
      ∃ E : Set (z.C A i).Points, (z.C A i).Layer E ∧
        (z.C A i).Displaced E L a k γ ∧ z.lower A i ⁻¹' E = z.test A b := by
  obtain ⟨a,k,R,d,ha,hk,hR,h⟩ := A.supply hl
  refine ⟨a,k,ha,hk,fun i γ hγ ↦ ?_⟩
  have hv := (z.scale_limit A).const_mul R
  rw [mul_zero] at hv
  filter_upwards [eventually_ge_atTop (d+i),hv.eventually
    (gt_mem_nhds (mul_pos hγ (z.down A i).pos))] with b hb hr
  let P := z.forward A b
  let c := P.scale (b-i)
  have he : z.scale b = c * z.scale i := z.along_scale A b (b-i) i (by omega)
  have hc : R*c < γ := by
    rw [← mul_lt_mul_iff_left₀ (z.down A i).pos,mul_assoc,← he]
    exact hr
  have hf := h P (b-i) (by omega)
  have h₀ : P.pt 0 = z.state b := z.along A b 0 b (by omega)
  have h₁ : P.pt (b-i) = z.state i := z.along A b (b-i) i (by omega)
  rw [h₀,h₁] at hf
  obtain ⟨F,hE,hD⟩ := hf
  refine ⟨_,hE,fun j u v h₁ h₂ h₃ h₄ h₅ ↦ hD j u v h₁ h₂ h₃ h₄ (hc.trans h₅),?_⟩
  ext p
  change Return.unwrap (z.C A b) (z.C A i) c (z.lower A i p) ∈ A.target (z.state b) 0 ↔
    z.lower A b p ∈ A.target (z.state b) 0
  rw [lower,Return.compose _ _ _ F (z.down A i),lower,he]

end Depth
end PMix.Reversal.Atlas
