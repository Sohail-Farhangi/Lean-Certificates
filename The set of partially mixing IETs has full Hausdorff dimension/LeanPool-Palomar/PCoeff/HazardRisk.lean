module

public import PCoeff.HazardCompact
public import PCoeff.HazardDecay
public import PCoeff.HazardFar

/-! # Vanishing of the exceptional directions in the normalized band -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Prism
namespace Hazard
open PMix.Rauzy Matrix Speed
open scoped Matrix Classical
variable {k N : ℕ} {x y z v : Fin k → ℝ} {p q r : Rows (Fin k)}
  {i j w : Fin k} {e f : Arrow (Fin k)} {l b : List (Arrow (Fin k))}
  {B D R a u δ ε : ℝ}


open Hinge Hinge.Strand
variable {Q : ℝ}

def risk (p : Rows (Fin k)) (Q u : ℝ) :=
  {y : Joint k | y.1 ∈ alarm p (rangeAt Q u) (thin u)}

def exposed (p : Rows (Fin k)) (i j w : Fin k) (Q a u : ℝ) :=
  facets p i j w a u ∩ (inflate i j w a u ⁻¹' risk p Q u)

theorem risk_split (L : Fan p i j w) (ha : 0 < a) (hu : 0 < u) (hr : 0 < R) :
    exposed p i j w Q a u ⊆ cropCap p j w a u (rangeAt Q u) (thin u) R ∪ far p R := by
  rintro ⟨x,z⟩ ⟨hx,hd⟩
  rcases le_or_gt (max (∑ m, x m) (∑ m, |z m|)) R with h|h
  · exact Or.inl (inside_cap L ha hu hr hx h hd)
  exact Or.inr ⟨facets_bowl L ha hu hx,h⟩

theorem compact_real (p : Rows (Fin k)) (j w : Fin k) (hu : 0 < u) (ha : u ≤ a)
    (hh : a ≤ 1) (hD : 1 ≤ D) (hd : 0 ≤ δ) (hr : 0 < R) :
    volume.real (cropCap p j w a u D δ R) ≤ R^k*(δ * tariff k (2/u) D)*(2*R)^k := by
  have ht := measureReal_nonneg.trans (cautioned p j w hu ha hh hD hd)
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (compact_volume p j w hu ha hh hD hd hr)
  rwa [ENNReal.toReal_ofReal (by positivity)] at he

theorem risk_small (L : Fan p i j w) (ho : (interior (Suspend.cone p)).Nonempty)
    (hQ : 0 < Q) (he : 0 < ε) : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ a, u ≤ a → a ≤ 1 →
    volume.real (exposed p i j w Q a u) < ε := by
  obtain ⟨R,hr,hf⟩ := far_small L.valid ho (half_pos he)
  have ht := ((dcost_zero k Q).const_mul (R^k)).mul_const ((2*R)^k)
  rw [mul_zero,zero_mul] at ht
  filter_upwards [PMix.Fixed.unit_small,ht.eventually (gt_mem_nhds (half_pos he))] with u hu hm a ha hb
  have hd := range_one hQ hu
  have hs : 0 ≤ thin u := sq_nonneg _
  have hv := compact_volume p j w hu.1 ha hb hd hs hr
  have hg : volume (far p R) < ∞ :=
    (measure_mono (show far p R ⊆ bowl p from fun _ h ↦ h.1)).trans_lt (bowl_finite L.valid ho)
  have ha' := hu.1.trans_le ha
  have hh := measureReal_mono (risk_split (Q:=Q) L ha' hu.1 hr)
    (measure_union_lt_top (hv.trans_lt ENNReal.ofReal_lt_top) hg).ne
  exact (hh.trans (measureReal_union_le _ _)).trans_lt
    ((add_lt_add ((compact_real p j w hu.1 ha hb hd hs hr).trans_lt hm) hf).trans_eq
      (add_halves ε))

end Hazard
end Prism
end PMix.Fixed
