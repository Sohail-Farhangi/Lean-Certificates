module

public import PCoeff.PortsSingle
public import PCoeff.PortsCharge

/-! # Determining the first row of an open passage -/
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


theorem mark_other (hn : i ≠ j) (r : ℝ) : mark r j i = 0 := by
  unfold mark
  split <;> simp [point,hn]

theorem step_read (hp : p.Valid) (hf : Faithful p)
    (h : Sail p z i r U j) (hne : i ≠ j) (hl : vector U i ≤ 1)
    (he : left p i + vector U - left p j = height p f)
    (ht : ∑ l, f l = 0) :
    f i = -mark (r-z i) i i := by
  obtain ⟨o,ho⟩ := terminal_of (hp.2.2 i).2
  have hh := congrFun (charge hp hf ho h he).2 i
  rw [ht,logbook,zero_smul,add_zero,Pi.sub_apply,Pi.add_apply,
    single_step h (.inl hne) hl,mark_other hne] at hh
  linarith only [hh]

theorem straight_top (hp : p.Valid) (hf : Faithful p)
    (h : Sail p z i r U j) (hne : i ≠ j)
    (hu : vector U = left p j - left p i) : r-z i < 0 := by
  have hl : vector U i ≤ 1 := by
    rw [hu,Pi.sub_apply]
    exact (sub_le_self _ (counts_nn _ _)).trans
      (Barrier.bound_prior hp.1 (fun a ↦ (hp.2.2 a).1) j i)
  have he : left p i + vector U - left p j = height p 0 := by rw [hu,nil]; abel
  have hh := step_read hp hf h hne hl he (by simp)
  by_contra hn
  simp [mark,hn,point] at hh

end Ports

end Riding

end Defect

end PMix.Fixed
