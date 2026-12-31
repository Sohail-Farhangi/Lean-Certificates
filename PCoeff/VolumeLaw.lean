module

public import PCoeff.TicketCompare

/-! # Volume comparability on all cylinder unions and the normalized return process -/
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


include C M hs hc in
theorem volume_law (H : Detector r A J) :
    Nonempty (Rare.Volumes (tapeLaw r A J) (gauge C M) (window C hs H)) := by
  obtain ⟨D,B,hD,hB,h⟩ := ticket_compare C M hs
  let G := gauge C M
  have he (n : ℕ) (s : ℤ) (E : Set (Block r A J n)) :
      D*G.mass E k ≤ (tapeLaw r A J).real (event s E) ∧
        (tapeLaw r A J).real (event s E) ≤ B*G.mass E k := by
    have hh : (k:ℝ) ∈ Set.Icc G.a G.b := Set.right_mem_Icc.mpr G.ab.le
    have hg : Summable (fun w : E ↦ G.wt k w.val) := (G.all_summable hh n).subtype (fun w ↦ w ∈ E)
    have ht : Summable (fun w : E ↦ ticket w.val) :=
      .of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun w ↦ (h n w.val).2) (hg.mul_left B)
    have hf : G.mass E k = ∑' w : E, G.wt k w.val := (tsum_subtype E (G.wt k)).symm
    rw [hf,sum_ticket C hs hc,← tsum_mul_left,← tsum_mul_left]
    exact ⟨(hg.mul_left D).tsum_le_tsum (fun w ↦ (h n w.val).1) ht,
      ht.tsum_le_tsum (fun w ↦ (h n w.val).2) (hg.mul_left B)⟩
  refine ⟨B⁻¹,D⁻¹,inv_pos.mpr hB,inv_pos.mpr hD,fun _ n s E ↦ ?_,fun _ n s E ↦ ?_⟩
  · exact (inv_mul_le_iff₀ hB).mpr (he n s E).2
  exact (le_inv_mul_iff₀ hD).mpr (he n s E).1

end Return

end PMix.Fixed
