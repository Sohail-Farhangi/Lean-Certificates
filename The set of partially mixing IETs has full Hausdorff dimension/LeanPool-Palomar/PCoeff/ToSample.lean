module

public import PCoeff.MakeLayer

/-! # From cylinders at finite depth to samples -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure
open scoped Classical
variable {ι α : Type} {G : Gauge α} {p : ℝ}

namespace Charts
open Site
variable (A : Charts G d) {D : ι → Site α} {l m : List ι} {n : ℕ}


variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  {X : Ω → Space d} [DecidableEq ι] [Fintype ι]
  {A} {M : ℕ} {W B K δ L : ℝ}

def Plan.toSample (T : Plan A D l (M*n) n W B (overhead K δ n) p L)
    (hd : A.F.D * exp (-A.F.a * depth D l) ≤ exp (-(n:ℝ))/2)
    (c : Choices D → Set Ω) (hc : ∀ u, ∃ i, u ∈ c i)
    (hν : ∀ i, ν.real (c i) ≤ overhead K δ n * (sample D).w i)
    (hx : ∀ i, ∀ u ∈ c i, X u ∈ A.F.tile (run D i l)) :
    Sample ν X M n (enlarge A.C W B) A.H A.U K p δ where
  ι := Choices D
  P := sample D
  x := A.width l
  cells := c
  cover := hc
  dominates := hν
  diameter := by
    intro i u hu
    rw [dist_eq_norm]
    exact (A.F.diameter (run D i l) _ (hx i u hu) _
      (A.f_range _ _ A.xmem).2).trans hd
  layers := T.layer
  close := T.covers

end Charts

end Radial

end PMix.Fixed
