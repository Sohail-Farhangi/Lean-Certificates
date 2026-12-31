module

public import PCoeff.LoftFloor

/-! # The two independent bounds at every branch prefix -/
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

theorem Covers.floor (hp : Standard p) (hx : ∀ i, 0 < x i) (ha : a ∈ base x)
    (hd : 0 < d) (h₁ : Run p x f n d a) (h₂ : Run p x g l d b)
    (hg : p.jump g = p.jump f)
    (hu : a-d < position p.top x i) (ht : position p.top x i ≤ a)
    (hb : Two p w) (hv : height p (g-f) = 0)
    (hc : Covers (p.iet x) n l a b d (∑ i, x i) α) :
    Floor α (position p.top (g-f) w) := by
  have hz := (anchors hp hx ha h₁ h₂ hg hu ht).1
  have hl := hc 0 ⟨le_rfl,ha.1.trans ha.2.le⟩
  rw [hz,add_zero] at hl
  have he (j) : band a d (position p.top x j) ≤ α + position p.top (g-f) j := by
    have hm : position p.top x j ∈ piece p.top x j :=
      ⟨le_rfl,lt_add_of_pos_right _ (hx j)⟩
    have hq := piece_subset_base hp.1.1 (fun l ↦ (hp.1.2.2 l).1) hx j hm
    have hh := hc _ ⟨hq.1,hq.2.le⟩
    rw [shade,delta,h₁.left hp.1 hx,h₂.left hp.1 hx] at hh
    have hs : position p.top (g-f) j = position p.top g j - position p.top f j :=
      (readFlag p.top j).map_sub g f
    linarith only [hh,hs]
  refine ⟨hl,(band_nn hd.le _ _).trans (he w),?_⟩
  intro h
  have hk := he i
  rw [band_on hu ht] at hk
  rcases hb _ hv i with h'|h'
  · simpa only [h',add_zero] using hk
  simpa only [h',h,add_zero] using hk

theorem corrected (hp : Standard p) (hx : ∀ i, 0 < x i)
    (hi : PMix.Window.Independent x) (hz : ∀ i, 0 < height p z i)
    (ha : a ∈ base x) (hd : 0 < d) (h₁ : Run p x f n d a) (h₂ : Run p x g l d b)
    (hv : height p (g-f) = 0)
    (hu : a-d < position p.top x i) (ht : position p.top x i ≤ a)
    (hm : (p.iet x)^[m+1] a = b) (hb : Two p w) (he : Gap p x d w) :
    2 ≤ 2*levy (p.iet x) n l m a b d + adjustment (p.iet x) n l a b d +
      position p.top (g-f) w := by
  have ht' := same_jump hv
  obtain ⟨h₀,h₃⟩ := both hp hx hi hz ha hd h₁ h₂ ht' (roof_eq hp.1 hv z).symm hu ht hm
  have h₄ := (hp.1.iet_mapsTo hx).iterate (m+1) ha
  rw [hm] at h₄
  exact combine (h₀.floor hp hx ha hd h₁ h₂ ht' hu ht hb hv)
    (h₃.floor hp hx ha hd h₁ h₂ ht' hu ht hb hv) (he ha h₄ h₁ h₂ hv)

end Loft
end Relay
end RankBand
end PMix.Fixed
