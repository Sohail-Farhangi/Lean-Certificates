module

public import PCoeff.BarrierBottom
public import PCoeff.InkCount

/-! # Every relevant horizontal route has length at most the alphabet size -/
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

open Stamp Stamp.Pane
variable {I J : Set (ℝ × ℝ)}


theorem short_vector (he : vector U = f) (hf : ∀ i, f i ≤ 1) :
    U.length ≤ k := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ hf i)
  rw [← he,Ink.total] at h
  simpa using h

theorem bound_prior (hn : B.Nodup) (hf : ∀ i, i ∈ B) (i j : Fin k) :
    vector (prior i B) j ≤ 1 := by
  rw [prior_check hn hf (x:=fun _ ↦ (1:ℝ)) (fun _ ↦ one_pos)]
  split <;> norm_num

theorem bound_none (hp : p.Valid) (i j l : Fin k) : profile p i j [] l ≤ 1 := by
  have he : vector ([] : List (Fin k)) = 0 := by ext; simp [vector,Rauzy.visits]
  rw [profile,he,Pi.sub_apply,Pi.sub_apply,height_eq,Suspend.up,dn,
    ← prior_span,← prior_span,zero_dotProduct,zero_dotProduct]
  linarith only [counts_nn (prior j p.top) l,bound_prior hp.1 (fun a ↦ (hp.2.2 a).1) i l]

theorem bound_one (hp : p.Valid) (i j l : Fin k) : profile p i i [j] l ≤ 1 := by
  rw [profile,sub_self,sub_zero,Traverse.Region.vector_one,height_eq,Suspend.up,dn,
    ← prior_span,← prior_span,single_dotProduct,single_dotProduct,one_mul,one_mul]
  linarith only [counts_nn (prior l p.bottom) j,bound_prior hp.1 (fun a ↦ (hp.2.2 a).1) l j]

end Barrier

end Riding

end Defect

end PMix.Fixed
