module

public import PCoeff.RillCode
public import PCoeff.RillRecord

/-! # Matching a recovered word with the prescribed signed class -/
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


namespace Rill
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}



open Prism.Shape Traverse.Region Return
variable {M₀ : List (Arrow (Fin k))} {J D n₁ : ℕ}

variable {v₁ v₂ : Fin k → ℝ} {m₀ : ℕ}


theorem code_of_value (ha : 0 < Edge.value p x z f s) :
    ∃ U, height p f = height p (vector U) := by
  obtain ⟨_,h⟩ := good_nonempty ha
  obtain ⟨U,_,_,he⟩ := h.2.2
  change row p _ = 0 at he
  rw [map_sub,sub_eq_zero] at he
  exact ⟨U,he.symm⟩

theorem Coded.equal (h : Coded p f) (hp : p.Valid) (hs : Edge.Separated p (height p z))
    (he : Edge.cost (height p z) w = height p z ⬝ᵥ f) :
    height p f = height p (vector w) := by
  obtain ⟨U,V,hh⟩ := h
  have hv : height p ((vector U-vector V)-f) = 0 := by
    change row p _ = 0
    rw [map_sub,map_sub,hh,sub_self]
  rw [← roof_eq hp hv,dotProduct_sub] at he
  have he' : Edge.cost (height p z) (w++V) = Edge.cost (height p z) U := by
    rw [cost_add,he,Edge.cost,Edge.cost,sub_add_cancel]
  have hb := hs _ _ he'
  change row p (vector (w++V)-vector U) = 0 at hb
  rw [append_vector,map_sub,map_add,sub_eq_zero] at hb
  change row p f = row p (vector w)
  rw [hh,← hb,add_sub_cancel_right]

theorem Coded.above (h : Coded p f) (hR : Room m x z d g)
    (hc : Calibrated Z hm (height p z ⬝ᵥ x)) (hK : 0 < height p z ⬝ᵥ x)
    (hμ : μ.real Set.univ = 1) (hsep : Edge.Separated p (height p z))
    (hs : |p.jump x ⬝ᵥ f| ≤ d) (ht : 0 < height p z ⬝ᵥ f)
    (he : error W (p.jump x ⬝ᵥ f) (height p z ⬝ᵥ f) ≤ u) (hu : u < 1) :
    Above p x z f (1-u) := by
  obtain ⟨w,hw⟩ := record_time hR hc hK hμ hs ht (he.trans_lt hu)
  have h₁ := h.equal Z.valid hsep hw
  have h₂ := exact_value hR hc hs hsep ht hw
  rw [Edge.value,seek_mass W hμ] at h₂
  refine ⟨fun j ↦ hs.trans (hR.wide j),?_⟩
  rw [Edge.value,good_eq p x _ h₁,h₂,mul_comm (1-u)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left he _) hK.le

end Rill
end Riding
end Defect
end PMix.Fixed
