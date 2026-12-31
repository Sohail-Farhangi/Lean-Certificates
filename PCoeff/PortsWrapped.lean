module

public import PCoeff.PortsWrap

/-! # Height restrictions on a wrapped top passage -/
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

namespace Ports
open Prism
variable {l h : Fin k}


theorem wrap_bounds (hp : p.Valid) (hf : Faithful p)
    (ht : Terminal p.top i) (hne : j ≠ i)
    (hh : Barrier.route p z i i [j] y) (hy : y < L p z i) :
    y < L p z j + z j ∧ ∀ l, left p j l < left p i l → l ≠ j → y < L p z l := by
  have hb := last_only hp hf hne hh
  obtain ⟨_,U,hU,he⟩ := hh
  rw [profile,sub_self,sub_zero,Traverse.Region.vector_one] at he
  rw [cost_one] at hU
  have hs : spanLen U z = -height p z j := by
    rw [span_vector,he,dotProduct_comm,← Arc.dual hp,dotProduct_single_one,height_jump,
      Pi.neg_apply,neg_neg]
  have h : y - height p z j - L p z i - spanLen U z < 0 := by
    linarith only [hy,hs]
  have ht' : L p z i+z i = ∑ a, z a := ht.total hp.1 (fun a ↦ (hp.2.2 a).1) z
  have hb' : R p z j+z j = ∑ a, z a := hb.total hp.2.1 (fun a ↦ (hp.2.2 a).2) z
  have hy' : L p z j+z j+(y-height p z j-L p z i-z i) = y := by
    rw [height_roof,roof]
    linarith only [ht',hb']
  constructor
  · have hr := turn_back hp hf hb hne.symm hU he h
    linarith only [hy',hr]
  intro l hl hj
  have hr := on_return hp hf ht hb hne.symm hU he h hl hj
  rwa [hy'] at hr

end Ports

end Riding

end Defect

end PMix.Fixed
