module

public import PCoeff.PlantSeparation
public import PCoeff.PlantStock

/-! # A common separation estimate for all sites -/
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

open Radial.Plant Radial.Site Radial.Charts
variable {ι : Type} [Fintype ι] {p₀ ε : ℝ} (F : Free (gauge C M) p₀ ι)
  (S : ℕ → Option (Bundle (Gaps r A J))) {E : List ι → ℕ → List ι → Prop}

variable {U : Set (Bundle (Gaps r A J))}


theorem all_separated (hu : U.Finite) (L : ℝ) :
    ∀ᶠ W : ℝ in atTop, ∀ j (i b : (sites F S j).letters), i ≠ b →
      ∀ x ∈ garden C U, ∀ y ∈ garden C U, L * exp (-2*W) <
        dist (widthMap ((sites F S j).word i) x) (widthMap ((sites F S j).word b) y) := by
  have ha : ∀ᶠ W : ℝ in atTop, ∀ i b : ι, i ≠ b →
      ∀ x ∈ garden C U, ∀ y ∈ garden C U, L * exp (-2*W) <
        dist (widthMap (F.word i) x) (widthMap (F.word b) y) := by
    refine eventually_all.mpr (fun i ↦ eventually_all.mpr fun b ↦ ?_)
    by_cases he : i = b
    · exact Eventually.of_forall fun _ hn ↦ (hn he).elim
    exact (pair_separation C hu (F.inj.ne he) L).mono fun _ h _ ↦ h
  filter_upwards [ha] with W hW j
  unfold sites
  cases S j with
  | none => exact hW
  | some w =>
    intro i b he
    change Unit at i b
    exact (he (Subsingleton.elim i b)).elim

end Return

end PMix.Fixed
