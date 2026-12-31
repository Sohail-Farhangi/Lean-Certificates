module

public import PCoeff.BarrierJump

/-! # An exterior landing cannot contain an intervening vertical letter -/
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


theorem excludes (hz : ∀ i, 0 < z i) (hc : Edge.cost z V < z i) : i ∉ V := by
  intro hi
  apply hc.not_ge
  have hh := Finset.single_le_sum (s:=Finset.univ) (f:=fun l ↦ z l * vector V l)
    (fun l _ ↦ mul_nonneg (hz l).le (counts_nn _ _)) (Finset.mem_univ i)
  exact (le_mul_of_one_le_right (hz i).le (one_le hi)).trans hh

theorem outside (hI : End p i B C) (hx : ∀ i, 0 < x i)
    (hd : spanLen C x ≤ x i) (ha : R p x i ≤ a) (hj : j ≠ i)
    (hf : follows p x V a b) (hb : b ∈ piece p.top x j)
    (hi : i ∉ V) (hs : Sail p z j t U i) (he : vector U = profile p i j V) :
    V = [] := by
  cases V with
  | nil => rfl
  | cons n V =>
    have hp := hI.valid
    have hr := first_jump hp hx hf hb he (first hs hj)
    have hn : n ∈ C := by
      have hm := (hp.2.2 n).2
      rw [hI.bottom,List.mem_append,List.mem_cons] at hm
      rcases hm with hm|rfl|hm
      · have hh := (arrives hp hx hf.1).2
        rw [hp.iet_apply hx hf.1] at hh
        exact (hh.not_ge ((hI.bot_tip hx hm).trans
          (ha.trans (le_add_of_nonneg_right hr)))).elim
      · exact (hi List.mem_cons_self).elim
      exact hm
    have h' : p.iet x a ∈ piece p.top x i := hI.late hx hn hd (arrives hp hx hf.1)
    cases V with
    | nil =>
      have hh : p.iet x a = b := hf.2
      rw [hh] at h'
      exact (hj (piece_unique hx hb h' (hp.2.2 j).1 (hp.2.2 i).1)).elim
    | cons o V =>
      have hh : p.iet x a ∈ piece p.top x o := hf.2.1
      have ho := piece_unique hx h' hh (hp.2.2 i).1 (hp.2.2 o).1
      exact (hi (by rw [ho]; simp)).elim

end Barrier

end Riding

end Defect

end PMix.Fixed
