module

public import PCoeff.PlantSurround
public import PCoeff.TapeEndpoint
public import PCoeff.Caught

/-! # A realized equality gives arbitrarily well framed finite guards -/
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

open Radial.Plant Beds
variable {a₀ : ℝ} {Y Z : ℤ → Bundle (Gaps r A J)} (H : Detector r A J)


theorem caught_hit (i : ℤ) (h : (window C hs (test r A J) a₀).hit (unroll Y) i) :
    Caught Y a₀ := by
  let ξ := unroll Y
  let G := part ξ i 1
  have h₀ : G 0 = ξ i := by simp [G,part]
  have hh : test r A J a₀ (G 0) (future C ξ (i+1)) (pastAt C hs ξ i) := by
    rw [h₀]; exact h
  obtain ⟨f,hf⟩ := mem_test.mp hh
  refine ⟨G,_,_,f,future_base C ξ (i+1),past_source C hs ξ i,hf,fun N ↦ ?_⟩
  obtain ⟨n,m,hn,hm,l,j,he⟩ := surround Y i N
  exact ⟨n,m,hn,hm,rearWord ξ i n,part ξ (i+1) m,
    future_tile C ξ (i+1) m,past_tile C hs ξ i n,l,j,he⟩

end Return

end PMix.Fixed
