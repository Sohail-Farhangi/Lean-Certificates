module

public import PCoeff.RelayAnchor

/-! # The boundary measure estimate without injectivity at other cuts -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


theorem measure_bound {G : Set ℝ} (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hi : PMix.Window.Independent x) (hz : ∀ i, 0 < height p z i)
    (hd : 0 < d) (hm : MeasurableSet G) (hg : G ⊆ good p x f (-d))
    (hA : ∀ a ∈ G, ∃ i, Anchored p i ∧ a-d < position p.top x i ∧ position p.top x i ≤ a) :
    volume.real G ≤ d := by
  have hsub : G ⊆ base x := fun a h ↦ good_base (hg h)
  rcases G.eq_empty_or_nonempty with h|⟨e,he⟩
  · simpa [h] using hd.le
  obtain ⟨v,o,ho,hv⟩ := run hd (hg he)
  have witness (a) : ∃ g n, a ∈ G → Run p x g n d a ∧ height p (g-f) = 0 := by
    by_cases h : a ∈ G
    · obtain ⟨g,n,hh⟩ := run hd (hg h)
      exact ⟨g,n,fun _ ↦ hh⟩
    exact ⟨v,o,fun h' ↦ (h h').elim⟩
  choose g n hw using witness
  let P := fun a ↦ delta (p.iet x) (n a) o a e a
  have hP : Account G (p.iet x) P e d := by
    intro a ha m hb
    obtain ⟨h₁,h₂⟩ := hw a ha
    obtain ⟨h₃,h₄⟩ := hw _ hb
    obtain ⟨i,hc,h₅,h₆⟩ := hA _ ha
    exact jump hp hx hi hz hd (hsub ha) h₁ h₃ ho ((same_jump h₂).trans (same_jump hv).symm)
      ((same_jump h₄).trans (same_jump hv).symm)
      ((roof_eq hp h₂ z).trans (roof_eq hp h₄ z).symm) rfl h₅ h₆
      (by rw [h₁.left hp hx,h₃.left hp hx,hc.same h₂,hc.same h₄])
  let K := (∑ i, (height p z i)⁻¹) * (height p z ⬝ᵥ v)
  have hK : 0 ≤ K := (capped hz ho e).1.trans (capped hz ho e).2
  have hb : ∀ a ∈ G, P a ∈ Icc (-K) K := by
    intro a ha
    obtain ⟨hu,ht⟩ := hw a ha
    have he' := capped hz ho a
    have ha' := capped hz hu a
    rw [roof_eq hp ht z,← roof_eq hp hv z] at ha'
    unfold P delta K
    constructor <;> linarith only [ha'.1,ha'.2,he'.1,he'.2]
  have : IsFiniteMeasure (volume.restrict (base x)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ico_lt_top⟩
  have hm' := hP.mean hd.le hK hb (Mosaic.raw_preserves hp hx) hm
  rw [Measure.real,Measure.restrict_apply hm,inter_eq_left.mpr hsub] at hm'
  have hr : (volume.restrict (base x)).real (Ioc (e-d) e) ≤ volume.real (Ioc (e-d) e) :=
    ENNReal.toReal_mono measure_Ioc_lt_top.ne (Measure.restrict_le_self _)
  rw [Real.volume_real_Ioc,sub_sub_cancel,max_eq_left hd.le] at hr
  exact hm'.trans hr

end Relay
end RankBand
end PMix.Fixed
