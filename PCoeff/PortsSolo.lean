module

public import PCoeff.PortsSingle
public import PCoeff.PortsCharge

/-! # An extra vertical letter forces the last bottom label -/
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


theorem solo (hp : p.Valid) (hf : Faithful p) (ho : Terminal p.bottom o)
    (h : Sail p z i r U i) (hne : j ≠ i) (he : vector U = height p (point j)) : j = o := by
  have ha : left p i + vector U - left p i = height p (point j) := by
    rw [he]
    abel
  have hv := congrFun (charge hp hf ho h ha).2 j
  have hm : j ∉ U := by
    intro hm
    have hn := Arc.hit U hm
    have hh := Arc.perpendicular hp (point j)
    rw [← he,point,dotProduct_single_one] at hh
    exact hn.ne hh.symm
  by_contra hn
  have hs (t : ℝ) : mark t i j = 0 := by unfold mark; split <;> simp [point,hne]
  rw [logbook,Pi.sub_apply,Pi.add_apply,Pi.add_apply,flips_zero hm,hs,hs] at hv
  simp [point,hn] at hv

theorem last_only (hp : p.Valid) (hf : Faithful p) (hne : j ≠ i)
    (h : Barrier.route p z i i [j] y) : Terminal p.bottom j := by
  obtain ⟨o,ho⟩ := terminal_of (hp.2.2 j).2
  obtain ⟨_,U,hU,he⟩ := h
  rw [profile,sub_self,sub_zero,Traverse.Region.vector_one] at he
  rwa [solo hp hf ho hU hne he]

end Ports

end Riding

end Defect

end PMix.Fixed
