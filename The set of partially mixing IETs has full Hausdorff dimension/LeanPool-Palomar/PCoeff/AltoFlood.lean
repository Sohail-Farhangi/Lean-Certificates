module

public import PCoeff.AltoNext

/-! # Upper bound for the measure of a finite grid sweep -/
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


open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}

open Meter

open Patrol Matrix
variable {J : List (Arrow (Fin k))}


def flood (W : Axes μ) (A : Set X) (τ : ℝ) (N : ℕ) :=
  ⋃ n ∈ Finset.range N, W.V.move (n*τ) ⁻¹' A

omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem bill (W : Axes μ) (ha : MeasurableSet A) (τ : ℝ) (N : ℕ) :
    μ.real (flood W A τ N) ≤ N*μ.real A := by
  refine (measureReal_biUnion_finset_le _ (fun n : ℕ ↦ W.V.move (n*τ) ⁻¹' A)).trans ?_
  have he (n : ℕ) : μ.real (W.V.move (n*τ) ⁻¹' A) = μ.real A :=
    (W.ver _).measureReal_preimage ha.nullMeasurableSet
  simp only [he,Finset.sum_const,Finset.card_range,nsmul_eq_mul,le_refl]

omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem passes (Z : Floor W p x z d P) (hr : r ∈ Icc 0 t)
    (hv : v ∈ G) (he : W.V.move r q = P (L p x j+v) 0) :
    q ∈ flood W (inside P p x z j G) (height p z j) (⌈t/height p z j⌉₊+1) := by
  obtain ⟨n,hn,hb⟩ := Alto.next (Z.high j) hr
  refine mem_iUnion₂.mpr ⟨n,hn,?_⟩
  rw [Set.mem_preimage]
  refine ⟨v,hv,_,hb,?_⟩
  rw [show (n:ℝ)*height p z j = r + ((n:ℝ)*height p z j-r) by ring,
    W.V.add,he,Z.up,zero_add,add_sub_cancel]

end Alto
end Riding
end Defect
end PMix.Fixed
