module

public import PCoeff.AxisMono

/-! # Polynomial germs form a ring -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}


namespace Axis
open Real
variable {η K : ℝ} {m n : ℕ} {a₁ t₁ : ℝ → ℝ}

variable {l r : ℕ × ℕ} {f g : ℝ → ℝ} {U V : ℝ → Prop}

theorem Poly.congr (h : Poly K η f) (he : f =ᶠ[𝓝[>] 0] g) : Poly K η g := by
  obtain ⟨ι,F,e,d,hf⟩ := h
  exact ⟨ι,F,e,d,he.symm.trans hf⟩

theorem Poly.add (hf : Poly K η f) (hg : Poly K η g) :
    Poly K η (fun u ↦ f u + g u) := by
  obtain ⟨ι,F,e,d,hf⟩ := hf
  obtain ⟨κ,G,e',d',hg⟩ := hg
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim e e',Sum.elim d d',?_⟩
  filter_upwards [hf,hg] with u hu hv
  rw [hu,hv,Fintype.sum_sum_type]
  rfl

theorem Poly.mul (hf : Poly K η f) (hg : Poly K η g) :
    Poly K η (fun u ↦ f u * g u) := by
  obtain ⟨ι,F,e,d,hf⟩ := hf
  obtain ⟨κ,G,e',d',hg⟩ := hg
  refine ⟨ι × κ,inferInstance,fun i ↦ e i.1 + e' i.2,fun i ↦ d i.1*d' i.2,?_⟩
  filter_upwards [hf,hg] with u hu hv
  rw [hu,hv,Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mono_add]
  ring

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
