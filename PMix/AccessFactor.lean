module

public import PMix.AccessPath

/-! # Uniform bounds on the scale of any fixed number of returns -/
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

variable {X : Type*} [MeasurableSpace X]

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)
open PMix.Isolation

theorem factor (j d : ℕ) :
    ∃ c ∈ Icc ((D.B⁻¹)^d) (((2:ℝ)⁻¹)^d),
      P.scale (j+d) = P.scale j * c ∧
      Return (A.layout (P.pt j)).board (A.layout (P.pt (j+d))).board c := by
  induction d with
  | zero =>
    exact ⟨1,by simp,by simp,Return.identity _⟩
  | succ d ih =>
    obtain ⟨c,hc,he,F⟩ := ih
    have G := A.returns (P.edge (j+d))
    have ha := (A.bounds (P.pt (j+d))).2.1
    refine ⟨_,⟨?_,?_⟩,?_,F.comp G⟩
    · rw [pow_succ]
      exact mul_le_mul hc.1 ha.1 (inv_pos.mpr (D.stretch (P.pt j).val.2.2).pos).le F.pos.le
    · rw [pow_succ]
      exact mul_le_mul hc.2 ha.2 G.pos.le (by positivity)
    rw [Nat.add_succ,scale,he,mul_assoc]

end Path
end PMix.Reversal.Atlas
