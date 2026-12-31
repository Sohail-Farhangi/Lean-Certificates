module

public import PCoeff.FerryPlace
public import PCoeff.TroveFits

/-! # The width of a later column is absent in the earlier gap -/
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


namespace Ferry
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}

open Meter

open Patrol Matrix
variable {J : List (Arrow (Fin k))}

open Glen

variable {q₁ q₂ q₃ q₄ : X} {γ : Bool} {d₀ : ℝ}


open Traverse.Bank

theorem untouched (h : Walk p J r₀) (hp : p.Valid) (hw : Widths J x a₀)
    (hf : facing p l U) (hg : |p.jump x l| < a₀ j) :
    p.jump (vector (itinerary J j)) l = 0 := by
  rw [hf.distance hp hw.positive] at hg
  have hz : ∀ m ∈ U, vector (itinerary J j) m = 0 := by
    intro m hm
    apply absent
    intro hi
    obtain ⟨A,B,rfl⟩ := List.append_of_mem hm
    rw [spanLen_append,show spanLen (m::B) x = x m + spanLen B x by simp [spanLen]] at hg
    linarith only [hg,Trove.fits h hw hi,spanLen_nonneg A hw.positive,spanLen_nonneg B hw.positive]
  have hn : spanLen U (vector (itinerary J j)) = 0 := by
    clear hg hf
    induction U with
    | nil => rfl
    | cons i U ih => simpa only [spanLen,List.map_cons,List.sum_cons,hz i (by simp),zero_add] using ih (fun m hm ↦ hz m (by simp [hm]))
  obtain ⟨a,A,B,hl,rfl⟩ := hf
  cases a <;> simp only [Rows.jump,orient]
  · rw [← neg_sub,distance_aux hp.1 (fun i ↦ (hp.2.2 i).1) hp.2.1
      (fun i ↦ (hp.2.2 i).2) hl,hn,neg_zero]
  rw [distance_aux hp.2.1 (fun i ↦ (hp.2.2 i).2) hp.1
    (fun i ↦ (hp.2.2 i).1) hl,hn]

end Ferry
end Riding
end Defect
end PMix.Fixed
