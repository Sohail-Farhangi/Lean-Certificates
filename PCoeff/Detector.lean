module

public import PCoeff.PastWord
public import PCoeff.FutureWord
public import PCoeff.SampleBand

/-! # A section window evaluated at the outer coordinates of a single return -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))

open Tape
variable {ξ ζ : Tape.Path (Gaps r A J)} {s t : ℤ}

variable {u b D : ℝ}


abbrev Detector (r : Rows (Fin k)) (A J : List (Arrow (Fin k))) :=
  ℝ → Gaps r A J → Space k → Space k → Prop

def emptyGap (r : Rows (Fin k)) (A J : List (Arrow (Fin k))) : Gaps r A J :=
  ⟨[],.nil r,fun _ _ _ _ ↦ Nat.zero_le _⟩

variable (H : Detector r A J)

def window (C : Cut r A J) (hs : Standard r) (H : Detector r A J) (u : ℝ) :
    Window (Gaps r A J) (Tape.Path (Gaps r A J)) where
  letters := id
  full := letI : Nonempty (Gaps r A J) := ⟨emptyGap r A J⟩
          fun w ↦ Tape.full w
  hit ξ s := H u (ξ s) (future C ξ (s+1)) (pastAt C hs ξ s)
  guard _ := guard u

theorem window_guard : Guarded (window C hs H) :=
  Eventually.of_forall fun _ _ _ h ↦ h.1

def Fades :=
  ∀ i, ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ x ∈ slice J, ∀ y ∈ source r A, ¬ H u i x y

theorem window_small (h : Fades H) :
    ∀ n w, ∀ᶠ u in 𝓝[>] (0:ℝ), w ∈ (window C hs H u).safe n := by
  intro n w
  filter_upwards [eventually_all.mpr fun i : Fin n ↦ h (w i)] with u hu ξ s hr a ha
  specialize hu ⟨a,ha⟩
  rw [← hr ⟨a,ha⟩] at hu
  exact hu _ (future_base C ξ (s+a+1)) _ (past_source C hs ξ (s+a))

end Return

end PMix.Fixed
