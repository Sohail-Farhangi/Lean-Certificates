module

public import PCoeff.PortsCycle
public import PCoeff.PortsTrace

/-! # Top-chain restriction after a wraparound -/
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


theorem after_wrap (hp : p.Valid) (ht : Terminal p.top i) (hb : Terminal p.bottom j)
    (hn : Next p z i n r) (hr : r-z i < 0) (hu : vector (i::U) = height p (point j)) :
    After p.top j n ∧ vector U = left p i - left p n := by
  have ha : After p.top j n := by
    rcases hn with hh|⟨_,h|⟨_,o,ho,h⟩⟩
    · exact (hr.not_ge hh.1).elim
    · exact (no_next hp.1 (fun l ↦ (hp.2.2 l).1) ht h).elim
    rwa [last_unique hb ho]
  refine ⟨ha,?_⟩
  have hv := full_cycle hp ht hb hu
  have he : left p n = left p j + point j := step_row ha
  rw [cons_vector,Traverse.Region.vector_one,← he] at hv
  exact add_left_cancel hv

theorem on_return (hp : p.Valid) (hf : Faithful p) (ht : Terminal p.top i)
    (hb : Terminal p.bottom j) (hne : i ≠ j)
    (hs : Sail p z i r U i) (hu : vector U = height p (point j))
    (he : r-spanLen U z < 0) (hl : left p j l < left p i l) (hj : l ≠ j) :
    L p z j + z j + (r-z i) < L p z l := by
  have hr := turn_back hp hf hb hne hs hu he
  cases hs with
  | stay =>
    have h₀ : vector ([] : List (Fin k)) = 0 := by ext; simp [vector,Rauzy.visits]
    have hh := congrFun (hf _ (hu.symm.trans h₀)) j
    simp [point] at hh
  | @step i n _ r U hn hs =>
    have ⟨ha,hv⟩ := after_wrap hp ht hb hn hr hu
    have ha' : L p z n = L p z j + z j := ha z
    rw [← ha']
    by_cases h : l = n
    · rw [h]
      exact add_lt_of_neg_right _ hr
    have hl' : left p n l < left p i l := by
      have hh : left p n = left p j + point j := step_row ha
      rw [hh,Pi.add_apply,point,Pi.single_eq_of_ne hj,add_zero]
      exact hl
    exact trace_top hp hf hs ht hv hl' h

end Ports

end Riding

end Defect

end PMix.Fixed
