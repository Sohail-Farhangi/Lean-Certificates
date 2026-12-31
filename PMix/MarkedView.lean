module

public import PMix.MarkedShadow
public import PMix.TheoremRecovery

/-! # Selecting simultaneous weak limits that reject twisted invariant functions -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096

open PMix.Twist
variable {ι : Type} [Countable ι] {M : ι → ProbabilityMeasure ℝ}


structure Admitted.SpectralView (M : ι → ProbabilityMeasure ℝ) (u : U.states ω)
    (J : ProbabilityMeasure Picture) (b k : ℕ → ℕ)
    (π : ι → ProbabilityMeasure (Book (n+2))) : Prop where
  high : Tendsto b atTop atTop
  late : Tendsto k atTop atTop
  state : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)
  law : Tendsto (fun j ↦ recordLaw U ω (b j) (k j)) atTop (𝓝 J)
  phases : ∀ i, Tendsto (marked U ω (M i) ∘ b) atTop (𝓝 (π i))
  alone : ∀ i, (A.Frame u).Alone (A.intrinsic u (J.map Prod.fst)) (π i : Measure (Book (n+2)))

def Admitted.Finish (M : ι → ProbabilityMeasure ℝ) : Prop :=
  ∀ {u : U.states ω} {J : ProbabilityMeasure Picture} {b k : ℕ → ℕ}
    {π : ι → ProbabilityMeasure (Book (n+2))},
    A.SpectralView M u J b k π → Depth.OffProduct J

theorem Admitted.choose_view {z : U.Tape} (hz : z ∈ U.actual ω)
    (hd : ∀ i, Cascade.Diffuse (M i) (U.roofAt ω)) :
    ∃ w ∈ shadow z, ∃ u b k π, A.SpectralView M u (w 0).2 b k π := by
  obtain ⟨v,hv,rfl⟩ := Marked.lift_tape A M hz
  obtain ⟨w,hw,u,hu,h⟩ := Marked.choose_shadow A hv hd
  obtain ⟨b,k,hb,hk,ht,_⟩ := Marked.realize_adjacent (Marked.actual_shadow hv hw)
  refine ⟨Marked.strip w,Marked.strip_shadow hw,u,b,k,(w 0).2,hb,hk,?_,
    ht.fst_nhds.snd_nhds,fun i ↦ tendsto_pi_nhds.mp ht.snd_nhds i,h⟩
  rw [hu]
  exact ht.fst_nhds.fst_nhds

end PMix.Reversal.Atlas
