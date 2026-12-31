module

public import PCoeff.PathEndpoints
public import PCoeff.JetTransport

/-! # Zero total entries certify a free excursion including the initial turns -/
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


namespace PathCost
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}


theorem free (Z : Floor W p x z d P) (hx : Independent x) (hg : |p.jump x l| ≤ x l)
    (hd : Keel.Facing β (L p x l) (R p x l))
    (hu : u ∈ Ico 0 (x l)) (hy : y ∈ Ico 0 (height p z l))
    (hv : v ∈ Ico 0 (x j)) (hb : b ∈ Ico 0 (height p z j))
    (he : W.V.move t (P (L p x l+u) y) = P (L p x j+v) b)
    (hc : Count x l β l j (v-u) 0) :
    Jet.Clear W P p x l y t 0 u := by
  intro a ha w hw h
  have h' : W.V.move (t-a) (P (L p x l+w) y) = P (L p x j+v) b := by
    rw [← h,← W.V.add,add_sub_cancel,he]
  obtain ⟨c,h₁,h₂,h₃⟩ := PathCost.count Z hg hd hu hy hw hy ha.1.le h
  obtain ⟨c',h₄,h₅,_⟩ := PathCost.count Z hg hd hw hy hv hb (sub_nonneg.mpr ha.2) h'
  have hh := h₂.join h₅
  rw [show w-u+(v-w) = v-u by ring] at hh
  have hl := Count.unique hx hh hc
  obtain ⟨n,hn⟩ := (h₃ (by linarith only [hl,h₁,h₄]) rfl).2
  exact ⟨n,by simpa using hn⟩

end PathCost
end Riding
end Defect
end PMix.Fixed
