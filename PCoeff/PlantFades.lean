module

public import PCoeff.PlantCode
public import PCoeff.Detector

/-! # All words over a fixed finite alphabet are simultaneously safe -/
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

variable {u : ℝ} (H : Detector r A J)


theorem safe_alphabet (h : Fades H) {U : Set (Gaps r A J)} (hU : U.Finite) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ n (w : Block r A J n), (∀ i, w i ∈ U) →
      w ∈ (window C hs H u).safe n := by
  filter_upwards [(hU.eventually_all).mpr (fun i _ ↦ h i)] with u hu n w hw ξ s hr i hi
  have he := hu _ (hw ⟨i,hi⟩)
  rw [← hr ⟨i,hi⟩] at he
  exact he _ (future_base C ξ (s+i+1)) _ (past_source C hs ξ (s+i))

end Return

end PMix.Fixed
