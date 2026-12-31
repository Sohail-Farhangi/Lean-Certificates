module

public import PCoeff.KeelCapture
public import PCoeff.DefectCross

/-! # Quantitative comparison with the primitive period of an active column -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed







namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

open scoped Matrix
variable {f : Fin k → ℝ} {hm : Measurable (Function.uncurry P)}
  {Z : Floor W p x z d P} {q : X} {r : ℝ} {w : List (Fin k)}


variable {r₀ : Rows (Fin k)} {e₀ : Arrow (Fin k)} {A : Set X} {G F : Set ℝ}
  {a₀ b₀ z₀ : Fin k → ℝ} {j₀ i₀ : Fin k} {s₀ : ℝ}

namespace Riding

open Prism.Hinge.Strand PMix.Sectors
variable {H : Motion X} {B C : List (Fin k)} {o : Fin k}

open Prism.Hinge
variable {c : ℝ} {U V : List (Fin k)}

open Absolute.Frame PMix.Window
variable {n m₁ : Fin k}


namespace Keel
variable {l : Fin k} {N : ℕ}


def price (N n : ℕ) : ℝ := 1+(N+1)*((N+1)*(4*n))

theorem active (Z : Floor W p x z d P) (hd : 0 < d) {T : ℝ} (hT : 0 < T)
    (hc : Calibrated Z hm T)
    (hx : Independent x) (hf : Grid f) (hf' : x ⬝ᵥ f = s) (hl : f l ≠ 0)
    (hg : |p.jump x l| + |s| ≤ x l) (hs : 0 < |s|) (ht : 0 ≤ t)
    (hb : t ≤ N * height p z l) {n : ℕ} (hn : |p.jump x l| + N*|p.jump x l| ≤ n*|s|) :
    error W (p.jump x l) (height p z l) ≤ price N n * error W s t := by
  let E := Beam.net W s (p.jump x l) (height p z l) n N
  have he : MeasurableSet E := Beam.net_meas ..
  refine le_trans (b:=μ.real (miss W s t ∪ E)) ?_ ((measureReal_union_le _ _).trans ?_)
  · apply le_of_mul_le_mul_left _ hT
    rw [error,hc _ (Defect.measurable ..),hc _ ((Defect.measurable ..).union he)]
    apply Finset.sum_le_sum
    intro i _
    apply measureReal_mono _ (measure_ne_top_of_subset inter_subset_left
      (Defect.cell Z hm i).finite_pane)
    rintro ⟨u,y⟩ ⟨⟨hu,hy⟩,h⟩
    exact ⟨⟨hu,hy⟩,capture Z hd hx hf hf' hl hg hs ht hb hn (i:=i) (u:=u) (y:=y) hu hy h⟩
  refine (add_le_add (le_refl (error W s t)) (Beam.net_price W s _ _ t n N)).trans_eq ?_
  unfold price
  ring

end Keel
end Riding
end Defect
end PMix.Fixed
