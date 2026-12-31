module

public import PCoeff.PortsAfter

/-! # The first step of a closed one-letter return must wrap -/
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


theorem full_cycle (hp : p.Valid) (ht : Terminal p.top i) (hb : Terminal p.bottom j)
    (hu : vector U = height p (point j)) :
    vector U = point i + (left p i - (left p j + point j)) := by
  have he := last_row hp ht hb
  rw [hu,← switch hp]
  calc
    _ = right p j + point j - point j - left p j := by abel
    _ = _ := by rw [← he]; abel

theorem turn_back (hp : p.Valid) (hf : Faithful p)
    (hb : Terminal p.bottom j) (hne : i ≠ j)
    (hs : Sail p z i r U i) (hu : vector U = height p (point j))
    (he : r-spanLen U z < 0) : r-z i < 0 := by
  have h : left p i + vector U - left p i = height p (point j) := by rw [hu]; abel
  have hr := congrFun (charge hp hf hb hs h).2 i
  have h₀ : U ≠ [] := by
    intro hU
    have h' : vector U = 0 := by ext; simp [hU,vector,Rauzy.visits]
    have hj := hf _ (hu.symm.trans h')
    have hj' := congrFun hj j
    simp [point] at hj'
  have hl : vector U i ≤ 1 := by
    have h' := Barrier.bound_one hp i j i
    rw [profile,sub_self,sub_zero,Traverse.Region.vector_one] at h'
    rw [hu]
    exact h'
  rw [logbook,Pi.sub_apply,Pi.add_apply,Pi.add_apply,single_step hs (.inr h₀) hl,
    Pi.smul_apply,smul_eq_mul,show mark (r-spanLen U z) i i = 0 by simp [mark,he]] at hr
  by_contra hn
  have h₁ : mark (r-z i) i i = 1 := by simp [mark,hn,point]
  have h₂ : point j i = 0 := by simp [point,hne]
  rw [h₁,h₂] at hr
  linarith only [hr]

theorem no_next (hn : B.Nodup) (hf : ∀ i, i ∈ B) (ht : Terminal B i)
    (ha : After B i j) : False := by
  have he := ht.total hn hf (point j)
  have hh := ha (point j)
  have hv : position B (point j) j = 0 := by
    have h := order_pair B hn (hf j) (hf j)
    rw [ite_eq_left rfl] at h
    unfold point
    linarith only [h]
  rw [sum_point] at he
  linarith

end Ports

end Riding

end Defect

end PMix.Fixed
