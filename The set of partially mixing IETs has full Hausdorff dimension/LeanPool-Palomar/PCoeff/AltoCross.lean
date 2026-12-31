module

public import PCoeff.AltoStop
public import PCoeff.AltoRoute

/-! # A path between the two columns must cross the first-arrival section -/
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


namespace Alto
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


theorem cross (Z : Floor W p x z d P)
    (hi : l ∈ itinerary J i) (hn : l ∉ itinerary J j)
    (hu : q ∈ inside P p x z i (Ico 0 (x i))) (ht : 0 ≤ t)
    (hj : W.V.move t q ∈ inside P p x z j (Ico 0 (x j))) :
    ∃ r ∈ Icc 0 t, ∃ v ∈ Ford.Passage J l j p x, W.V.move r q = P (L p x j+v) 0 := by
  obtain ⟨u,hu,y,hy,rfl⟩ := hu
  have hij : i ≠ j := by rintro rfl; contradiction
  obtain ⟨U,b,h,hb,h₀⟩ := route Z hij hu hy ht hj
  rw [follows] at h
  obtain ⟨V,c,h₁,hc,h₂,h₃⟩ := stop h.2 hb Z.high
  have h₄ : follows p x (i::V) (L p x i+u) c := ⟨h.1,h₁⟩
  have h₅ : height p z i ≤ Edge.cost (height p z) (i::V) ∧
      Edge.cost (height p z) (i::V) ≤ y+t := by
    rw [show i::U = [i]++U by rfl,Edge.cost_add,Edge.cost_one] at h₀
    rw [show i::V = [i]++V by rfl,Edge.cost_add,Edge.cost_one]
    exact ⟨le_add_of_nonneg_right (Edge.cost_nn Z.high _),by linarith only [h₀,h₃]⟩
  refine ⟨Edge.cost (height p z) (i::V)-y,
    ⟨sub_nonneg.mpr (hy.2.le.trans h₅.1),by linarith only [h₅.2]⟩,
    c-L p x j,⟨⟨sub_nonneg.mpr hc.1,sub_lt_iff_lt_add'.mpr hc.2⟩,i::V,L p x i+u,?_,?_,?_⟩,?_⟩
  · simp [hij.symm,h₂]
  · exact List.mem_flatMap.mpr ⟨i,List.mem_cons_self,hi⟩
  · rwa [add_sub_cancel]
  rw [Z.up,add_sub_cancel,add_sub_cancel]
  simpa only [add_zero] using Riding.climb Z h₄ 0

end Alto
end Riding
end Defect
end PMix.Fixed
