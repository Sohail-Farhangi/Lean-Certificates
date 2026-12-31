module

public import PCoeff.LoftRows

/-! # Locating a head between the standard pivots -/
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


variable {w h : Fin k} {L R : List (Fin k)}

theorem locate (hp : p.Valid) (hx : ∀ i, 0 < x i) (ha : a ∈ base x)
    (hr : p.top = R++[w]) (hl : p.top = h::L)
    (hd : 0 ≤ a-d) (hu : a-d < position p.top x i) (ht : position p.top x i ≤ a) :
    a-d < position p.top x w ∧ x h ≤ a := by
  have hm : position p.top x i ∈ piece p.top x i := ⟨le_rfl,lt_add_of_pos_right _ (hx _)⟩
  constructor
  · by_contra! he
    have hc : position p.top x i ∈ piece p.top x w :=
      ⟨he.trans hu.le,(ht.trans_lt ha.2).trans_eq (right_end hp.1 (fun j ↦ (hp.2.2 j).1) hr x).symm⟩
    have hh := piece_unique hx hm hc (hp.2.2 i).1 (hp.2.2 w).1
    rw [hh] at hu
    exact hu.not_ge he
  by_contra! he
  have hz : position p.top x h = 0 := by simp [hl,position]
  have hc : position p.top x i ∈ piece p.top x h := by
    rw [piece,hz,zero_add]
    exact ⟨hd.trans hu.le,ht.trans_lt he⟩
  have hh := piece_unique hx hm hc (hp.2.2 i).1 (hp.2.2 h).1
  rw [hh,hz] at hu
  exact hu.not_ge hd

theorem anchors (hp : Standard p) (hx : ∀ i, 0 < x i) (ha : a ∈ base x)
    (h₁ : Run p x f n d a) (h₂ : Run p x g l d b)
    (hg : p.jump g = p.jump f)
    (hu : a-d < position p.top x i) (ht : position p.top x i ≤ a) :
    shade (p.iet x) n l a b d 0 = 0 ∧
    (∃ r, a-d < r ∧ 0 ≤ r ∧ delta (p.iet x) l n b a r = 0) ∧
    ∃ r, r ≤ a ∧ r ≤ ∑ i, x i ∧
      delta (p.iet x) l n b a r = shade (p.iet x) n l a b d (∑ i, x i) := by
  obtain ⟨hp,h,w,L,R,_,hl,hr⟩ := hp
  have he : p.top = (h::L)++[w] := hl
  have hh : p.bottom = (w::R)++[h] := hr
  have h₀ : position p.top x h = 0 := by simp [hl,position]
  have hm := (hp.iet_mapsTo hx).iterate n ha
  rw [h₁.endpt] at hm
  obtain ⟨h₃,h₄⟩ := locate hp hx ha he hl hm.1 hu ht
  refine ⟨?_,⟨_,h₃,hm.1.trans h₃.le,?_⟩,x h,h₄,h₄.trans ha.2.le,?_⟩
  · rw [shade,delta,← h₀,h₂.left hp hx,h₁.left hp hx,h₀]
    rw [band,probe,probe,ite_eq_right hm.1.not_gt,ite_eq_right ha.1.not_gt]
    simp [hl,position]
  · rw [delta,h₂.left hp hx,h₁.left hp hx]
    have hv := congrFun hg w
    simp only [Rows.jump,hr,position,↓reduceIte] at hv
    linarith only [hv]
  rw [delta,at_second hp hx h₂ hl hh,at_second hp hx h₁ hl hh,shade,delta,
    at_full hp hx h₂ he,at_full hp hx h₁ he,hg,band,probe,probe,ite_eq_left hm.2,ite_eq_left ha.2]
  ring

end Loft
end Relay
end RankBand
end PMix.Fixed
