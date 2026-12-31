module

public import PCoeff.PlantSupply

/-! # Turning padded insertion into the pressure lower bound -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset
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


theorem calibrate (B : Boundary C M (window C hs H))
    (π : Equiv.Perm (Fin k)) (g : Bool)
    (h : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ p ∈ Ico a (k:ℝ),
      supplied C M hs H u p (lengths π g (both u))) :
    (sectionOf C M _ B).Calibration (charts C M hs hc) π g := by
  filter_upwards [h] with u hu p hp he
  obtain ⟨q,hq,h⟩ := hu p hp
  obtain ⟨n,⟨U,hU,ha⟩,hn⟩ := (h.and (Plant.choose he q hq)).exists
  obtain ⟨ι,hι,F,hf,hs',hm⟩ := hn U hU
  have ht := ha F ⟨hf,hm⟩ hs'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact plantable_model C M hs hc F ht hp.1 hε

end Return

end PMix.Fixed
