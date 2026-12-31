module

public import PCoeff.TideReport

/-! # Strict location of a newly made right corner -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


namespace Tide
open Prism

open Harbor Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}

namespace Back


theorem interior_walk (h : Walk p l q) (hp : p.Valid)
    (hz : product ℝ l *ᵥ z ∈ interior (cone p)) : z ∈ interior (cone q) := by
  have hc : Continuous (fun z ↦ product ℝ l *ᵥ z) :=
    (product ℝ l).mulVecLin.continuous_of_finiteDimensional
  exact mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (hc.continuousAt (mem_interior_iff_mem_nhds.mp hz))
      fun _ h' ↦ cone_walk h hp h')

theorem over (he : Step p e q) (hp : p.Valid)
    (hz : e.matrix ℝ *ᵥ z ∈ interior (cone p)) (hs : e.side = Side.bottom) :
    0 < ∑ i, z i := by
  have hc : Continuous (fun z ↦ e.matrix ℝ *ᵥ z) :=
    (e.matrix ℝ).mulVecLin.continuous_of_finiteDimensional
  have ht : Tendsto (fun t : ℝ ↦ z - t • (1 : Fin k → ℝ)) (𝓝[>] 0) (𝓝 z) := by
    have hh : Continuous (fun t : ℝ ↦ z - t • (1 : Fin k → ℝ)) := by fun_prop
    simpa [ContinuousWithinAt] using (hh.continuousWithinAt (s:=Ioi 0) (x:=0))
  obtain ⟨t,ht,hh⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    ((hc.continuousAt.tendsto.comp ht).eventually (mem_interior_iff_mem_nhds.mp hz))).exists
  have hm := hh.1 e.loser
  have ha := (signed he hp (z-t • (1 : Fin k → ℝ))).lose_tail
  rw [hs,Rows.losing] at ha
  change 0 ≤ position p.top (e.matrix ℝ *ᵥ (z-t • (1 : Fin k → ℝ))) e.loser at hm
  rw [ha] at hm
  simp [Finset.sum_sub_distrib] at hm
  have hk : 0 < k := Fin.pos e.loser
  exact (mul_pos (Nat.cast_pos.mpr hk) ht).trans_le hm

end Back

end Tide
end RankBand
end PMix.Fixed
