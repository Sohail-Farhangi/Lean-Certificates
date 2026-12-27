module
public import Revision.YDGood

/-! A bounded dilation gives a uniform lower bound for each centered family, with constants depending on the system, event and family. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.FinitePattern
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Polynomial
open scoped ENNReal
def Strong (Z : Process) : Prop :=
  ∀ A, Z.Pos A → ∀ F : Set R, F.Finite → (∀ p ∈ F, p.eval 0 = 0) →
    ∃ L : ℕ, ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ n : ℤ, ∃ k : ℕ, 0 < k ∧ k ≤ L ∧
      δ ≤ Z.μ (conf Z A F (k*n))

theorem one {Z : Process} (hz : Subsingleton Z.Y) : Strong Z := by
  intro A ha F _ _
  refine ⟨1,_,ha.2,fun n => ⟨1,by decide,le_rfl,measure_mono ?_⟩⟩
  exact fun z h => ⟨h,fun _ _ => by rw [hz.elim (Z.R _ z) z]; exact h⟩

def timesFor (F : Set R) : Set Time := (fun p : R => fun t : ℤ => p.eval t) '' F

theorem conf_eq {Z : Process} (B : Set Z.Y) (F : Set R) (t : ℤ) :
    conf Z B F t = Z.Part B (timesFor F) t := by
  ext x
  simp [conf,Process.Part,timesFor]

theorem lower {c d η : ℝ≥0∞} (hc : 0 < c) (ht : c ≠ ⊤)
    (he : η ≤ c*d) : η / c ≤ d :=
  (ENNReal.div_le_iff hc.ne' ht).mpr ((mul_comm c d) ▸ he : η ≤ d*c)

end Katznelson.Lifting.Averaging.FinitePattern
end
