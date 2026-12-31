module

public import PCoeff.Principal

/-! # The pressure transition now depends only on geometric hit tests -/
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

open Sector
variable {U V : Set (Space k)}

open Rare
variable {b : ℝ} {w : Block r A J n}

variable (H : Detector r A J) {u ρ κ : ℝ}


include hc in
theorem fixed_frequency (D : Data (gauge C M) (window C hs H))
    (V : Volumes (tapeLaw r A J) (gauge C M) (window C hs H))
    (hp : Principal C hs H κ) :
    Nonempty (Frequency (tapeLaw r A J) (window C hs H) (scale k) κ) := by
  have := tape_one C hs hc
  obtain ⟨L,hL,hl⟩ := hp.single
  have hm := V.mixing 0 (process_local C M hs hc H)
  refine ⟨L,V.K,best (tapeLaw r A J) (window C hs H 0),firstMass C hs H,hL,hp.pos.le,
    fun _ ↦ hm,?_,stationary_hits C M hs hc H V D,hp.limit⟩
  filter_upwards [hl] with u hu i
  exact (marked_cover C hs hc H u i).trans hu

include hc in
theorem fixed_leading (B : Boundary C M (window C hs H)) (hk : 4 ≤ k)
    (hp : Principal C hs H κ) :
    let S := sectionOf C M (window C hs H) B
    let c := κ / (2*S.gauge.rateCut)
    0 < c ∧ (∀ t, 0 < t → t < c → S.belowOne t) ∧
      (∀ t, c < t → S.aboveOne t) := by
  let S := sectionOf C M (window C hs H) B
  obtain ⟨V⟩ := volume_law C M hs hc H
  obtain ⟨F⟩ := fixed_frequency C M hs hc H S.data V hp
  exact ⟨div_pos hp.pos (mul_pos (by norm_num) (S.gauge.rate_pos S.data)),
    @Section.rate_transition k κ S (inferInstance : MeasurableSpace (Tape.Path (Gaps r A J)))
      (tapeLaw r A J) (tape_one C hs hc) hk F V hp.pos⟩

end Return

end PMix.Fixed
