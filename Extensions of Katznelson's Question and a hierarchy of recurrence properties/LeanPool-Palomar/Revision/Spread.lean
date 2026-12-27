module
public import Revision.Base

/-! A finite odometer coordinate and a small fiber distance uniformly control any continuous test. -/
@[expose] public section
noncomputable section
namespace Katznelson.Drive
open Finset
open scoped Tower.Chain
open Set TopologicalSpace Filter Topology


namespace Periods
variable (P : Periods) {G : Type} [MetricSpace G] [CompactSpace G]

theorem window {f : P.Base × G → ℝ} (hf : Continuous f) {ε : ℝ} (he : 0 < ε)
    {r : ℕ → ℝ} (hm : Antitone r) (hr : Tendsto r atTop (𝓝 0)) :
    ∃ j, ∀ p q : P.Base × G, P.coord j p.1 = P.coord j q.1 → dist p.2 q.2 ≤ r j →
      |f p - f q| < ε := by
  let V := P.Base × G
  let A (j : ℕ) := {x : V × V | P.coord j x.1.1 = P.coord j x.2.1 ∧
    dist x.1.2 x.2.2 ≤ r j ∧ ε ≤ |f x.1 - f x.2|}
  have hc (j : ℕ) : IsClosed (A j) := by
    exact (isClosed_eq ((P.coord_cont j).comp continuous_fst.fst)
      ((P.coord_cont j).comp continuous_snd.fst)).inter
      ((isClosed_le (continuous_fst.snd.dist continuous_snd.snd) continuous_const).inter
        (isClosed_le continuous_const ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).abs))
  have hd (i : ℕ) : A (i+1) ⊆ A i := fun _ h =>
    ⟨P.lower (Nat.le_succ i) h.1,h.2.1.trans (hm (Nat.le_succ i)),h.2.2⟩
  by_contra! h
  have hn (j : ℕ) : (A j).Nonempty := by
    obtain ⟨p,q,h₁,h₂,h₃⟩ := h j
    exact ⟨(p,q),h₁,h₂,h₃⟩
  obtain ⟨⟨p,q⟩,hx⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A hd hn
      (hc 0).isCompact hc
  have hh := mem_iInter.mp hx
  have hb : p.1 = q.1 := Subtype.ext (funext fun i => (hh i).1)
  have hv : dist p.2 q.2 ≤ 0 := ge_of_tendsto hr (Eventually.of_forall fun j => (hh j).2.1)
  have hpq : p = q := Prod.ext hb (dist_le_zero.mp hv)
  have hh' : ε ≤ |f p - f q| := (hh 0).2.2
  rw [hpq,sub_self,abs_zero] at hh'
  exact he.not_ge hh'

end Periods

end Katznelson.Drive
end
