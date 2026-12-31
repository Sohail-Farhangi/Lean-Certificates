module

public import PCoeff.BarrierConsent

/-! # Read a bottom-interval point in the signed cell convention -/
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

omit [MeasurableEq X] [IsFiniteMeasure μ]

namespace Barrier
open Prism.Shape
variable {l h : Fin k}


theorem cellar (Z : Floor W p x z d P) (hu : u ∈ Ico 0 (x j)) (hy : y ∈ Ico (R p z j) 0) :
    Here p z j (y-R p z j) ∧ P (R p x j+u) y = cell P p x z j u (y-R p z j) := by
  constructor
  · rw [Here,roof]
    exact ⟨add_nonneg (Z.above _) (sub_nonneg.mpr hy.1),by linarith only [hy.2]⟩
  rw [cell,← Z.over _ _ hu,roof]
  congr 1
  ring

theorem bottom_rule (Z : Floor W p x z d P) (hd : 0 < d) (hz : 0 ≤ ∑ l, z l)
    (hx : Independent x) (hs : 0 ≤ s) (hu : u ∈ Ico 0 (x j)) (hy : y ∈ Ico (R p z j) 0)
    (hv : v ∈ Ico 0 (x n)) (ht : Here p z n t)
    (he : P (R p x j+u) (y+K) = cell P p x z n v t)
    (hf : Grid f) (ha : x ⬝ᵥ f = v + s - u) (hb : z ⬝ᵥ f = t - (y-R p z j)) :
    P (R p x j+u) y ∈ seek W (-s) K ↔ ∃ U, Sail p z n t U j ∧ vector U = f := by
  obtain ⟨hr,ho⟩ := cellar Z hu hy
  rw [test hs,Z.up,he,ho,passage Z hd hz hs hv hu ht hr]
  constructor
  · rintro ⟨U,hU,hh,_⟩
    refine ⟨U,hU,read_grid hx (vector_grid _) hf ?_⟩
    rw [← span_vector,ha,hh,add_sub_cancel_right]
  rintro ⟨U,hU,h⟩
  exact ⟨U,hU,by rw [span_vector,h,ha,sub_add_cancel],by rw [span_vector,h,hb,sub_sub_cancel]⟩

end Barrier

end Riding

end Defect

end PMix.Fixed
