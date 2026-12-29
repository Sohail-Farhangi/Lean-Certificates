module
public import Covers.PureTail
public import Covers.BitTail
public import Covers.Catalog

/-! Every ergodic law has one eventual profile, with a common quantitative tail. -/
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

theorem settled.test {x : D.X} {p : S} (h : settled x p) (k : ℕ) :
    x ∈ yes D k ↔ p.val k = true := by
  constructor
  · intro hx
    obtain ⟨t,ht,ht'⟩ := (h.and (show ∀ᶠ t in atTop, (profile t x).mass (bit k true) = 1 from hx)).exists
    rw [ht] at ht'
    change hit p.val (bit k true) = 1 at ht'
    by_contra hn
    rw [hit_no hn] at ht'
    exact zero_ne_one ht'
  intro he
  exact h.mono fun t ht => by rw [ht]; exact hit_yes he

theorem stable_assignment (hs : IsClosed S) (h : B.flow.ErgodicLaw μ) :
    ∃ p : S, (∀ᵐ x ∂(μ:Measure D.X), settled x p) ∧ Accurate D err p μ := by
  have ht := settled_ae hs h.1
  obtain ⟨x,⟨p,hp⟩,hu⟩ := (ht.and (ae_all_iff.mpr (yes_agree h))).exists
  have hh : ∀ᵐ y ∂(μ:Measure D.X), settled y p := by
    filter_upwards [ht,ae_all_iff.mpr hu] with y hy he
    obtain ⟨q,hq⟩ := hy
    have heq : p = q := by
      apply Subtype.ext
      funext k
      have eq := (hp.test k).symm.trans ((he k).trans (hq.test k))
      revert eq
      cases p.val k <;> cases q.val k <;> simp
    exact heq.symm ▸ hq
  refine ⟨p,hh,fun n => le_trans ?_ (calm_mass h.1 n)⟩
  apply measure_mono_ae
  filter_upwards [hh] with y hy
  exact fun hn hc => hn (back_point hc hy)

theorem assignment (hs : IsClosed S) (h : B.flow.ErgodicLaw μ) :
    ∃ p : S, Accurate D err p μ := by
  obtain ⟨p,_,hp⟩ := stable_assignment hs h
  exact ⟨p,hp⟩

end Katznelson.Eleven.Tempo
end
