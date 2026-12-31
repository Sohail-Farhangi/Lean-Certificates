module

public import PCoeff.LoftRight
public import PCoeff.LoftLeft
public import PCoeff.LoftAnchors

/-! # Two rank estimates across the same successful return -/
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


def Covers (T : ℝ → ℝ) (n l : ℕ) (a b d u α : ℝ) :=
  ∀ t ∈ Icc (0:ℝ) u, 0 ≤ α + shade T n l a b d t

theorem both (hp : Standard p) (hx : ∀ i, 0 < x i)
    (hi : PMix.Window.Independent x) (hz : ∀ i, 0 < height p z i)
    (ha : a ∈ base x) (hd : 0 < d) (h₁ : Run p x f n d a) (h₂ : Run p x g l d b)
    (hg : p.jump g = p.jump f) (hh : height p z ⬝ᵥ f = height p z ⬝ᵥ g)
    (hu : a-d < position p.top x i) (ht : position p.top x i ≤ a)
    (hm : (p.iet x)^[m+1] a = b) :
    let c := levy (p.iet x) n l m a b d
    Covers (p.iet x) n l a b d (∑ i, x i) c ∧
    Covers (p.iet x) n l a b d (∑ i, x i) (c + adjustment (p.iet x) n l a b d) := by
  obtain ⟨h₀,⟨r,h₃,h₄,h₅⟩,⟨s,h₆,h₇,h₈⟩⟩ := anchors hp hx ha h₁ h₂ hg hu ht
  have hl := later hp.1 hx hz ha h₁ h₂ hh hm
  obtain ⟨j,hj⟩ : ∃ j, m+1+l = n+(j+1) := ⟨m+l-n,by omega⟩

  have h₉ := (hp.1.iet_mapsTo hx).iterate n ha
  rw [h₁.endpt] at h₉
  intro c
  have hs : c = pay (p.iet x) b d a (m+1) - delta (p.iet x) l n b a a := rfl
  have hb := levy_next hp.1 hx ha h₁ h₂ hg hm hj
  constructor
  · intro t hv
    refine right_all h₁.endpt hm hj (next_inj (orbit_inj hp.1 hx hi hz ha)) ?_ ?_
      h₀ h₃ h₅ h₄ hv.1
    · intro j h
      have hw := opening hp.1 hx hd.le h₁ h₂ hg ha hs h
      rwa [hm,band_on (sub_lt_self _ hd) le_rfl] at hw
    have hw := init hd.le hs
    rwa [hm,band_on (sub_lt_self _ hd) le_rfl,band_on (sub_lt_self _ hd) le_rfl,sub_self] at hw
  intro t hv
  refine left_all h₁.endpt hm hj ?_ ?_ h₆ h₈ h₇ hv.2
  · intro j h
    exact (band_nn hd.le _ _).trans (opening hp.1 hx hd.le h₁ h₂ hg h₉ hb h)
  have hw := init hd.le hb
  have hf : band a d (a-d) = 0 := by
    rw [band,probe,probe,ite_eq_right (lt_irrefl _),ite_eq_right (sub_le_self _ hd.le).not_gt,sub_zero]
  rw [hf,sub_zero] at hw
  exact (band_nn hd.le _ _).trans hw

end Loft
end Relay
end RankBand
end PMix.Fixed
