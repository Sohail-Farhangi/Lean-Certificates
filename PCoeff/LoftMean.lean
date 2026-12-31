module

public import PCoeff.LoftAccount

/-! # Averaging the corrected rank -/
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


namespace Loft
variable {α β : ℝ} {M N : ℕ}

variable {w : Fin k}

theorem measure_bound {G : Set ℝ} (hp : Standard p) (hx : ∀ i, 0 < x i)
    (hi : PMix.Window.Independent x) (hz : ∀ i, 0 < height p z i)
    (hd : 0 < d) (hm : MeasurableSet G) (hg : G ⊆ good p x f (-d))
    (ht : Two p w) (hG : Gap p x d w)
    (hA : ∀ a ∈ G, ∃ i, a-d < position p.top x i ∧ position p.top x i ≤ a) :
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
  let P := fun a ↦ delta (p.iet x) (n a) o a e a - credit p x a d (n a) w
  have hP : Account G (p.iet x) P e d := account hp hx hi hz hd hsub hA ht hG ho hv hw
  let K := (∑ i, (height p z i)⁻¹) * (height p z ⬝ᵥ v)
  have hK : 0 ≤ K := (capped hz ho e).1.trans (capped hz ho e).2
  have hb : ∀ a ∈ G, P a ∈ Icc (-(2*K)) (2*K) := by
    intro a ha
    obtain ⟨hu,ht⟩ := hw a ha
    have he' := capped hz ho a
    have ha' := capped hz hu a
    have hq := credit_bdd hz hd.le hu w
    rw [roof_eq hp.1 ht z,← roof_eq hp.1 hv z] at ha' hq
    unfold P delta K
    constructor <;> linarith only [ha'.1,ha'.2,he'.1,he'.2,hq.1,hq.2]
  have : IsFiniteMeasure (volume.restrict (base x)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ico_lt_top⟩
  have hm' := hP.mean hd.le (by positivity : 0 ≤ 2*K) hb (Mosaic.raw_preserves hp.1 hx) hm
  rw [Measure.real,Measure.restrict_apply hm,inter_eq_left.mpr hsub] at hm'
  have hr : (volume.restrict (base x)).real (Ioc (e-d) e) ≤ volume.real (Ioc (e-d) e) :=
    ENNReal.toReal_mono measure_Ioc_lt_top.ne (Measure.restrict_le_self _)
  rw [Real.volume_real_Ioc,sub_sub_cancel,max_eq_left hd.le] at hr
  exact hm'.trans hr


end Loft
end Relay
end RankBand
end PMix.Fixed
