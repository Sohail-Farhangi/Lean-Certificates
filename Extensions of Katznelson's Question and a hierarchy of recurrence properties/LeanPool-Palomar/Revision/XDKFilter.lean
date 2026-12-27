module
public import Revision.XDKInduct
public import Revision.XDKSign

/-! On positive times with no visits to the band, the two weighted correlations dominate the ordinary one. -/
@[expose] public section
noncomputable section
namespace Katznelson.Steps.Bands
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace ComplexConjugate
open Lifting.Averaging Lifting.Averaging.Walsh Lifting.Averaging.Weight

open Polynomial Lifting
def weighted (f : ℤ → ℝ) (s : ℕ) (α : ℝ) (n : ℤ) :=
  f n * (beat α (X^(s+1)) n).re

theorem no_band {s : ℕ} {α : ℝ} {f : ℤ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (h : ∀ n ∈ band (s+1) α, f n = 0) (n : ℕ) (hn : 0 < n) :
    f n + weighted f s (α+α) n ≤ 2 * weighted f s α n := by
  have e (b : ℝ) : weighted f s b n = f n * (e ((n:ℝ)^(s+1)*b)).re := by
    simp [weighted,beat]
  rw [e,e,mul_add]
  by_cases hv : n ∈ band (s+1) α
  · simp [h n hv]
  have ht : ‖(↑((n:ℝ)^(s+1)*α) : UnitAddCircle)‖ ≤ (1:ℝ)/4 := by
    exact le_of_not_ge (fun hu => hv ⟨hn,hu⟩)
  have hh := mul_le_mul_of_nonneg_left (cosine_bound _ ht) (hf n)
  linarith

theorem two_modes (Z : Process) (s : ℕ) (A : Set Z.Y) (hA : MeasurableSet A) (B : Run)
    {α : ℝ} (ha : Irrational α) :
    (law B).E (weighted (fun n => Z.μ.real (hits Z s (fun _ => A) n)) s α) = 0 :=
  vanish Z B ha s (p:=X^(s+1)) (by simp) (fun _ => A) (fun _ => hA)

end Katznelson.Steps.Bands
end
