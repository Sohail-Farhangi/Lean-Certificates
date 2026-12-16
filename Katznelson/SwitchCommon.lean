module
public import Katznelson.SwitchMotion

/-! Use any common upper bound, in particular the finite maximum of possibly different local spectral tolerances. -/
@[expose] public section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I] {G U : I → Type}
   [∀ i, AddCommGroup (G i)] [∀ i, Fintype (U i)] {B : ℕ}

theorem common {s : ∀ i, Fin B → U i → G i} {β : I → ℝ} {b : ℝ}
    (h : ∀ i, Fair (s i) (β i)) (hb : ∀ i, β i ≤ b) :
    Fair (simultaneous s) b := by
  apply joint
  intro i ψ
  exact ⟨(h i ψ).bounded,fun j k hjk hlate => ((h i ψ).early j k hjk
    ⟨hlate.1,(hb i).trans_lt hlate.2⟩).trans (hb i)⟩

end Katznelson.Channels
end
