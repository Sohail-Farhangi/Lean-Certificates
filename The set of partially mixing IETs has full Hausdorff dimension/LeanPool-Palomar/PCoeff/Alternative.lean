module

public import PCoeff.ReadTiles
public import PCoeff.Reindex

/-! # A dichotomy on finite endpoint tiles implies the pressure hypothesis -/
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

open Pressure.Gauge
variable (H : Detector r A J) {c : Block r A J 1} {w v : Block r A J n}


def Stable (u : ℝ) (w : Block r A J n) (c : Block r A J 1) (v : Block r A J n) :=
  guard u (Fin.append (Fin.append w c) v) ∧
  ∀ x ∈ tile v, ∀ y ∈ reverseTile w, H u (c 0) x y

def Alternative :=
  ∃ D b : ℝ, 1 ≤ D ∧ 0 < b ∧ ∃ j₀ : ℕ, ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ j ≥ j₀,
    ∀ (c : Block r A J 1) (w v : Block r A J j), ∀ x ∈ tile v, ∀ y ∈ reverseTile w,
      H u (c 0) x y → Stable H u w c v ∨
        Sample r u c w v (Pressure.budget D (roof 1 c)) (exp (-b*j))

theorem friction (h : Alternative H) : SampleBand (window C hs H) := by
  obtain ⟨D,b,hD,hb,j₀,h⟩ := h
  refine ⟨D,b,hD,hb,j₀,?_⟩
  filter_upwards [h] with u hu j hj c w v hw
  rw [recut_bad] at hw
  obtain ⟨⟨ξ,s,hr,hh⟩,hf⟩ := hw
  obtain ⟨he,hx,hy⟩ := read_tiles C hs hr
  change H u (ξ (s+j)) (future C ξ (s+j+1)) (pastAt C hs ξ (s+j)) at hh
  rw [he] at hh
  apply (hu j hj c w v _ hx _ hy hh).resolve_left
  intro h
  apply hf
  refine ⟨h.1,fun ζ t ht ↦ ?_⟩
  obtain ⟨he',hz,hy'⟩ := read_tiles C hs ht
  change H u (ζ (t+j)) _ _
  rw [he']
  exact h.2 _ hz _ hy'

end Return

end PMix.Fixed
