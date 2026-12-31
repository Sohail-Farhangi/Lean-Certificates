module

public import PCoeff.ShellDyadic
public import PCoeff.ShellScale

/-! # Partitioning the window by the second gauge -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Shell
open Radial Sector MeasureTheory.Measure Module
open scoped Matrix Classical
variable {k : ℕ} {s t : ℝ} {x y : Space k}
  {G F : Set (Space k × Space k)} {P Q : Space k × Space k → ℝ}
  {L M : Space k →ₗ[ℝ] ℝ} {H : Space k →ₗ[ℝ] Space k}
  {U V X Y : Set (Space k)} {m : ℝ}


structure Stable (G : Set (Space k × Space k)) : Prop where
  meas : MeasurableSet G
  inv : ∀ (t : ℝ), 0 < t → ∀ {a}, a ∈ G → dilate t a ∈ G

structure Gauge (G : Set (Space k × Space k)) (P : Space k × Space k → ℝ) : Prop where
  meas : Measurable P
  pos : ∀ a ∈ G, 0 < P a
  hom : ∀ (t : ℝ), 0 < t → ∀ a, P (dilate t a) = t * P a

def strip (G : Set (Space k × Space k)) (P : Space k × Space k → ℝ) :=
  G ∩ P ⁻¹' Ioc (1:ℝ) 2

def cell (G : Set (Space k × Space k)) (P Q : Space k × Space k → ℝ) (n : ℤ) :=
  strip G P ∩ (fun a ↦ 2^n * Q a) ⁻¹' Ioc (1:ℝ) 2

theorem strip_meas (hg : Stable G) (hp : Gauge G P) : MeasurableSet (strip G P) :=
  hg.meas.inter (measurableSet_Ioc.preimage hp.meas)

theorem cell_meas (hg : Stable G) (hp : Gauge G P) (hq : Gauge G Q) (n : ℤ) :
    MeasurableSet (cell G P Q n) :=
  (strip_meas hg hp).inter (measurableSet_Ioc.preimage (measurable_const.mul hq.meas))

theorem decompose (hg : Stable G) (hp : Gauge G P) (hq : Gauge G Q) :
    volume (strip G P) = ∑' n : ℤ, volume (cell G P Q n) := by
  have hs : strip G P = ⋃ n : ℤ, cell G P Q n := by
    ext a
    constructor
    · intro ha
      obtain ⟨n,hn⟩ := choose (hq.pos a ha.1)
      exact mem_iUnion.mpr ⟨n,ha,hn⟩
    intro ha
    obtain ⟨n,hn⟩ := mem_iUnion.mp ha
    exact hn.1
  rw [hs]
  apply measure_iUnion _ (cell_meas hg hp hq)
  intro i j hij
  exact Set.disjoint_left.mpr fun a ha hb ↦ hij (unique (hq.pos a ha.1.1) ha.2 hb.2)

end Shell
end PMix.Fixed
