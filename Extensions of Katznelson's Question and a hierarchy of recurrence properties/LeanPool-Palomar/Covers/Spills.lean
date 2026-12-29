module
public import Covers.Pulse
public import Covers.CountLaw

/-! Translation in one finite hub controls the probability of an exceptional rank. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)
open scoped ENNReal

open Belief Belief.Law
variable {B} {μ : ProbabilityMeasure D.X}

theorem count_spill {r : Specs} {t : ℕ} (A : UnitAt r t) (x : Torus) :
    Switches.Less (dust t) (fun i : A.H => (summit A (x + Hub.token A.dial i)).tail ≠ 0) := by
  classical
  intro C hc
  obtain ⟨b,hb⟩ := (Hub.peak (Hub.N A.H) x).2
  let f : A.H → A.H := (A.point x b + ·)
  have hi : Injective f := fun _ _ h => add_left_cancel h
  rw [← Finset.card_image_of_injective C hi]
  apply A.rare
  intro z hz
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
  change Switches.light (A.face (A.point x b + u)) = true
  obtain ⟨h1,h2⟩ := A.move x u b
  rw [← h1]
  by_contra! h
  exact hc _ hu (Iris.fuse_full _ _ b (A.hill_on (h2.trans hb) (Bool.eq_false_iff.mpr h)))

theorem spill_mass (h : B.flow.InvariantLaw μ) (t : ℕ) :
    (μ:Measure D.X) (spill D t) ≤ ENNReal.ofReal (dust t) := by
  refine orbit_count _ (fun i : (D.A t).H => changeAt D t 1 (Hub.token (D.A t).dial i))
    (fun _ => change_preserves h _ _ _) (spill_open t).measurableSet ?_
  intro x C hc
  apply count_spill (D.A t) (D.base x t 1) C
  intro i hi
  have he := hc i hi
  simpa only [spill,mem_ofPred_eq,changed_base,and_self,ite_true,add_comm] using he

end Katznelson.Eleven.Tempo
end
