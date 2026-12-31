module

public import PCoeff.AxisRing

/-! # Polynomial germs: parameters and basic operations -/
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

theorem basic (K η : ℝ) (l : ℕ × ℕ) (a : ℝ) :
    Poly K η (fun u ↦ a * mono K η l u) := by
  refine ⟨Unit,inferInstance,fun _ ↦ l,fun _ ↦ a,Eventually.of_forall fun u ↦ ?_⟩
  rw [Fintype.sum_unique]

theorem const (K η a : ℝ) : Poly K η (fun _ ↦ a) := by
  simpa only [mono,pow_zero,mul_one] using basic K η (0,0) a

theorem width_poly (K η : ℝ) : Poly K η (width η) := by
  simpa only [mono,pow_one,pow_zero,mul_one,one_mul] using basic K η (1,0) 1

theorem tilt_poly (K η : ℝ) : Poly K η (tilt K η) := by
  simpa only [mono,pow_one,pow_zero,mul_one,one_mul] using basic K η (0,1) 1

theorem Poly.neg (h : Poly K η f) : Poly K η (fun u ↦ -f u) := by
  simpa only [neg_one_mul] using (const K η (-1)).mul h

theorem Poly.sub (hf : Poly K η f) (hg : Poly K η g) :
    Poly K η (fun u ↦ f u - g u) := by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg

theorem sum {ι : Type*} {f : ι → ℝ → ℝ} (A : Finset ι) (h : ∀ i ∈ A, Poly K η (f i)) :
    Poly K η (fun u ↦ ∑ i ∈ A, f i u) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const ..
  | @insert i A hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ hl ↦ h _ (Finset.mem_insert_of_mem hl))

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
