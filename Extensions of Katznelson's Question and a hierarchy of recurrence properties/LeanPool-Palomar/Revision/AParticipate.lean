module
public import Revision.AMotion
public import Revision.ACount

/-! All compact-invariant probes follow the rigid sequence; one fiber rotation realizes the unit shift. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
variable {Z P : Plane} {K : Type} [Group K] [MetricSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {ν : Measure K}
  [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
namespace Bundle
variable (p : Bundle Z P ν) (x : P.H)

open Spectral

theorem take_array {n : ℕ → Pair} (ht : Tendsto (fun i => P.U (n i) x) atTop (𝓝 x)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ z ∂Z.μ, Tendsto
      (fun i => (fun a => p.field x z (a+n (ψ i)))) atTop (𝓝 (p.field x z)) := by
  obtain ⟨ψ,hmono,hψ⟩ := p.cluster x ht
  have hh := ae_all_iff.mpr fun a => (Z.mp a).quasiMeasurePreserving.ae hψ
  refine ⟨ψ,hmono,?_⟩
  filter_upwards [hh,p.all_rules x] with z hz he
  apply tendsto_pi_nhds.mpr
  intro a
  have ha := ((regular ν).A (p.c a z)⁻¹).continuous.continuousAt.tendsto.comp (hz a)
  have he' := he a 0
  rw [zero_add] at he'
  rw [he']
  refine ha.congr' (Eventually.of_forall fun i => ?_)
  dsimp only [comp_apply]
  rw [add_comm]
  exact (he _ _).symm

theorem by_one {V : Times} (h : Resolves V Z) (hx : Quiet V P x) :
    ∀ᵐ z ∂Z.μ, ∃ g : K, ∀ a,
      (regular ν).A g (p.field x z a) = p.field x z (a+b 1) := by
  have hf (t) (_ : t ∈ (diagonal ν).tests) :
      Measurable (t ∘ p.field x) := t.continuous.measurable.comp (p.field_m x)
  have hr (t) (ht : t ∈ (diagonal ν).tests) : Follows V Z (t ∘ p.field x) := by
    intro n hn φ hφ
    obtain ⟨ψ,_,hψ⟩ := p.take_array x (n:=fun i => b (n (φ i))) ((hx n hn).comp hφ)
    refine ⟨ψ,?_⟩
    filter_upwards [hψ,p.all_rules x] with z hz he
    refine ((t.continuous.tendsto _).comp hz).congr' (Eventually.of_forall fun i => ?_)
    let c := b (n (φ (ψ i)))
    have hh : (fun a => p.field x z (a+c)) =
        (diagonal ν).act (p.c c z)⁻¹ (p.field x (Z.S c z)) := funext (he c)
    exact (congrArg t hh).trans (ht.2 _ _)
  filter_upwards [(diagonal ν).identify h hf hr,p.all_rules x] with z hz he
  obtain ⟨g,hg⟩ := hz
  refine ⟨(p.c (b 1) z)⁻¹*g,fun a => ?_⟩
  rw [(regular ν).mul,he]
  exact congrArg ((regular ν).A _) (congrFun hg a)

end Bundle

end Katznelson.Lifting.Averaging
end
