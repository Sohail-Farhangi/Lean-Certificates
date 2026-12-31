module

public import PMix.SeenPair

/-! # Commuting the observation with a true integer shift -/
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

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



theorem toss_comm (x : Row (n+2)) (a b : ℕ) (p : Plane) :
    toss x a (toss x b p) = toss x b (toss x a p) := by
  apply Prod.ext
  · change (exchange (evenOrder n) x)^[a] ((exchange (evenOrder n) x)^[b] p.1) =
      (exchange (evenOrder n) x)^[b] ((exchange (evenOrder n) x)^[a] p.1)
    rw [← Function.iterate_add_apply,add_comm a b,Function.iterate_add_apply]
  rfl

def march (U : Atlas n) (ω : ℕ → Fin U.L.m) (t : ℝ) (j : ℕ) :=
  Prod.map (translate U ω t j) (translate U ω t j)

include A in
theorem step_scan (j : ℕ) (t : ℝ) (hp : p ∈ squareUnit) :
    translate U ω t j ((U.stage ω j).scan p) =
      (U.stage ω j).scan (toss (U.family.parameter ω) (delay U ω t j) p) := by
  unfold translate scaleAt roofAt
  rw [(U.stage ω j).source_scan (U.family.normalized ω) (A.scale_pos j) hp]

include A in
theorem step_observe (j k : ℕ) (t : ℝ) :
    march U ω t j ∘ observe U ω j k =ᵐ[μ.prod μ]
      observe U ω j k ∘ toss (U.family.parameter ω) (delay U ω t j) := by
  filter_upwards [square_full,(toss_mp (U.family.normalized ω) k).quasiMeasurePreserving.ae
    square_full] with p hp hk
  simp only [Function.comp_apply,march,observe,Prod.map_apply,A.step_scan _ _ hp,
    A.step_scan _ _ hk,toss_comm (U.family.parameter ω) k (delay U ω t j)]

end Admitted
end PMix.Reversal.Atlas
