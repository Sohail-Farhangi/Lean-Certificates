module

public import PCoeff.PrincipalStrict
public import PCoeff.PrincipalSigned

/-! # A nonempty block of rare intervals with a bounded aggregate -/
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

theorem choice (hk : 3 ≤ k) (ho : (interior (cone p)).Nonempty) :
    ∃ S : Finset (Fin k), S.Nonempty ∧ i ∉ S ∧ j ∉ S ∧
      (∀ m ∈ S, height p z i * x m ≤ slack k * ε) ∧
      spanLen C x * |∑ m ∈ S, z m| ≤ 6*ε := by
  have hp := T.toDeal.positive
  have h₀ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hp
  by_cases hs : (C.toFinset.erase j).Nonempty
  · refine ⟨C.toFinset.erase j,hs,?_,Finset.notMem_erase _ _,?_,by
      linarith only [T.suffix_signed,hp]⟩
    · exact fun hh ↦ T.suffix_list.2 (List.mem_toFinset.mp (Finset.mem_of_mem_erase hh))
    intro m hm
    obtain ⟨hj,hc⟩ := Finset.mem_erase.mp hm
    unfold slack
    linarith only [T.bottom (List.mem_toFinset.mp hc) hj,hp,h₀]
  obtain ⟨U,V,he⟩ := T.middle
  obtain ⟨_,hi,hj⟩ := T.nodup he
  refine ⟨V.toFinset,?_,by simpa using hi,by simpa using hj,?_,T.middle_signed he⟩
  · cases V with
    | nil =>
      exfalso
      apply T.strict hk ho (T.isolated hs)
      intro y
      simpa [spanLen] using T.middle_eq he y
    | cons a V => exact ⟨a,by simp⟩
  intro m hm
  have hv := List.mem_toFinset.mp hm
  unfold slack
  linarith only [T.top (show m ≠ i by rintro rfl; exact hi hv)
    (T.middle_after he hv),hp,h₀]

end Principal

end Ports

end Riding

end Defect

end PMix.Fixed
