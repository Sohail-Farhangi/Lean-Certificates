module

public import Mathlib.Algebra.Polynomial.Roots
public import PMix.PhaseExitNull
public import PMix.PhaseReject

/-! # A finite-root condition has probability zero for two independent records -/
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

open PMix.Twist PMix.Sectors PMix.Isolation


open scoped Classical ComplexConjugate

variable {π : Measure (Book (n+2))}

theorem exit_nontorsion (he : ExitNull π) (hu : ∀ᵐ z ∂π, Tuned z) :
    ∀ᵐ z ∂π, ∀ᵐ w ∂π, ¬ Path.Torsion (quotient z w) := by
  filter_upwards [hu] with z hz
  have ha (a : Fin (n+2) → ℂ) : ∀ᵐ w ∂π, exits w ≠ a :=
    ae_iff.mpr (by simpa using he a)
  let F (k : ℕ) := Polynomial.nthRootsFinset k (1:ℂ)
  have h (k : ℕ) : ∀ᵐ w ∂π, ∀ r : Fin (n+2) → ↥(F k),
      exits w ≠ (fun i ↦ conj ((r i).val / exits z i)) :=
    ae_all_iff.mpr fun _ ↦ ha _
  filter_upwards [ae_all_iff.mpr h] with w hw
  rintro ⟨k,hk,h'⟩
  let r (i : Fin (n+2)) : ↥(F k) :=
    ⟨exits (quotient z w) i,(Polynomial.mem_nthRootsFinset hk 1).mpr (h' i)⟩
  apply hw k r
  funext i
  have hn : exits z i ≠ 0 := by
    intro ho
    have h₁ : ‖exits z i‖ = 1 := hz.unit _
    simp [ho] at h₁
  change exits w i = conj (exits z i * conj (exits w i) / exits z i)
  rw [mul_div_cancel_left₀ _ hn,starRingEnd_self_apply]

end PMix.Reversal.Atlas
