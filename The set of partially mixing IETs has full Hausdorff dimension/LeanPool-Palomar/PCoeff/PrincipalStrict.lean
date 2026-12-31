module

public import PCoeff.PrincipalSuffix
public import PCoeff.FogSwap

/-! # The bottom alternative to a nonempty intermediate block -/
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

open Barrier
variable {ε : ℝ}

variable {δ : ℝ} {S : Finset (Fin k)}

namespace Principal
variable (T : Principal p x z i j B C ε)
include T

theorem isolated (hs : ¬ (C.toFinset.erase j).Nonempty) : C = [j] := by
  have he (m) (hm : m ∈ C) : m = j := by
    by_contra h
    exact hs ⟨m,Finset.mem_erase.mpr ⟨h,List.mem_toFinset.mpr hm⟩⟩
  have hv := T.seen
  have hn := T.suffix_list.1
  cases C with
  | nil => contradiction
  | cons a D =>
    have ha := he a List.mem_cons_self
    cases D with
    | nil => rw [ha]
    | cons b D =>
      have hb := he b (List.mem_cons_of_mem _ List.mem_cons_self)
      exact ((List.nodup_cons.mp hn).1 (by simp [ha,hb])).elim

theorem strict (hk : 3 ≤ k) (ho : (interior (cone p)).Nonempty)
    (hs : C = [j]) (hu : After p.top j i) : False := by
  apply no_swap hk T.last.valid ho T.last.top _ hu
  · intro y
    have he := T.last.jump y
    have ht := T.last.end_top y
    have hb : Terminal p.bottom j := ⟨B++[i],by simp [T.last.bottom,hs]⟩
    have hh := hb.total T.last.valid.2.1 (fun m ↦ (T.last.valid.2.2 m).2) y
    rw [hs,Rows.jump] at he
    simp only [spanLen,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at he
    unfold Mosaic.tip at ht
    linarith only [he,ht,hh]
  exact ⟨B++[i],by simp [T.last.bottom,hs]⟩

end Principal

end Ports

end Riding

end Defect

end PMix.Fixed
