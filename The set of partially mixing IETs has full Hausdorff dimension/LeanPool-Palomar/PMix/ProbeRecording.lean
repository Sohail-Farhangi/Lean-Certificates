module

public import PMix.TileDiagonal
public import PMix.ProbeGap
public import PMix.ReelLadder

/-! # Separation for all measurable events on a typical component -/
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
variable {g : X → U.states ω} {p : X → Graph}

variable [StandardBorelSpace X] [Nonempty X] {Y : Type*} [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {w : X → Y}
    {I : Type*} {T : I → X → X} {R : ℤ → X → X}
    (H : Components.Frame μ T w R) [Countable I] [MeasurableEq Y]


def FirmAt (u : U.states ω) (ν : Measure (A.Frame u).Pair) (e b : ℝ) :=
  A.Joining u ν ∧ ((∀ᵐ q ∂ν, q.1 = q.2) ∨
    ∀ E : Set (A.Frame u).Points, MeasurableSet E → ∀ t : ℝ, 0 ≤ t →
      e < (A.Frame u).area.real ((A.Frame u).fault E t) →
      b < ν.real ((A.Frame u).clash E))

theorem firmAt_recording {τ : I → X → ℝ} (L : A.Recording μ w R T g p τ)
    {e : ℝ} (he : 0 < e) :
    ∃ b > 0, ∀ᵐ x ∂μ, A.FirmAt (g x) (A.sampled g p H.kernel x) e b := by
  obtain ⟨d,hd,hl⟩ := A.limit_motion (half_pos he)
  obtain ⟨b,hb,h⟩ := A.isolated_recording H L hd
  have ht := A.stack_law H L.obs L.freeze L.link L.stack
  have hr := ae_all_iff.mpr fun i : ℕ ↦ ((H.levels 1).iterate i).quasiMeasurePreserving.ae
    (L.link.and (h.and ht))
  refine ⟨b/2,half_pos hb,?_⟩
  filter_upwards [hr] with x hh
  let P : U.Path ω := ⟨fun i ↦ g ((R 1)^[i] x),fun i ↦ by
    rw [Function.iterate_succ_apply']
    exact (hh i).1⟩
  let ρ := A.sampled g p H.kernel
  let J : P.Law A := fun j ↦ ρ ((R 1)^[j] x)
  have ht' : P.Transport A J := by
    intro i
    let F (y : X) := MeasurePreserving (Return.pairMap (A.Frame (g ((R 1)^[i] x)))
      (A.Frame (g y)) (g ((R 1)^[i] x)).val.2.1) (ρ y) (ρ ((R 1)^[i] x))
    change F ((R 1)^[i+1] x)
    rw [Function.iterate_succ_apply']
    exact (hh i).2.2
  have hj : A.Joining (P.pt 0) (J 0) := (hh 0).2.1.1
  refine ⟨hj,or_iff_not_imp_left.mpr ?_⟩
  intro hn E hm t ht₀ hw
  have ha (j : ℕ) : P.IsolatedAt A j (J j) b (e/2) := by
    intro F hF hfl s hs hw'
    rcases (hh j).2.1.2 with hdiag | hgap
    · exfalso
      apply hn
      change ∀ᵐ q ∂J 0, q.1 = q.2
      rw [← (P.initial A ht' j).map_eq]
      have : MeasurableEq (P.rows A 0).Points := (P.rows A 0).measurable_eq
      refine (ae_map_iff (P.initial A ht' j).measurable.aemeasurable
        (measurableSet_eq_fun measurable_fst measurable_snd)).mpr ?_
      filter_upwards [hdiag] with q hq
      exact congrArg (Return.unwrap (P.rows A 0) (P.rows A j) (P.scale j)) hq
    exact hgap _ hF hfl (hl _ _ hF hfl s hs hw')
  exact P.strong_gap A hb (half_pos he) ht' hj ha hm ht₀ (by rwa [show 2*(e/2)=e by ring])

end Admitted
end PMix.Reversal.Atlas
