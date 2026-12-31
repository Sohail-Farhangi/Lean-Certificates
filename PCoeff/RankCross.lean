module

public import PCoeff.RankBalance
public import PCoeff.EdgeCrossing

/-! # Crossing the entire winning label forces unequal endpoint counts -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {v : Fin k → ℝ}

namespace Rank
open Finset
variable {m n : ℕ} {f g h u y : Fin n → ℝ} {A' B' : Fin n → Fin k}

variable {T : ℝ → ℝ} {P Q R : Fin (n+1) → ℝ}

variable {X Y : Fin k → ℝ}

variable {e : Arrow (Fin k)}


theorem unbalanced (hp : p.Valid) (hx : ∀ i, 0 < x i) (hf : follows p x U a b)
    (hne : U ≠ []) (hc : Clear p x U a b)
    (ha : a ∈ piece p.top x i) (hb : b ∉ piece p.bottom x j)
    (he : ∀ t ∉ Icc b a, (t ∈ piece p.top x i ↔ t ∈ piece p.bottom x j)) :
    vector U i ≠ vector U j := by
  have hh := balance hp hx hf hne (fun m hm hm' ↦ he _ (hc m hm hm'))
  simpa [bit,ha,hb,sub_ne_zero] using (show vector U i - vector U j ≠ 0 by
    rw [hh]; simp [bit,ha,hb])

theorem cross (h : Step p e r) (hp : p.Valid) (hw : WidthStep e x Y)
    (hf : follows p x U a b) (hne : U ≠ []) (hc : Clear p x U a b)
    (ha : a ∈ off e x Y) (hb : b < position (p.winning e.side) x e.winner) :
    vector U e.winner ≠ vector U e.loser := by
  have H := h.cuts hp hw
  let W := piece (p.winning e.side) x e.winner
  let L := piece (p.losing e.side) x e.loser
  have hL : L = off e x Y := by unfold L; rw [piece,H.lose_tail]; rfl
  have hW : W = piece (r.winning e.side) Y e.winner ∪ off e x Y := split_win H hw
  have haW : a ∈ W := hW.symm ▸ (show a ∈ piece (r.winning e.side) Y e.winner ∪ off e x Y
    from Or.inr ha)
  have haL : a ∈ L := hL.symm ▸ ha
  have hbW : b ∉ W := fun ht ↦ hb.not_ge ht.1
  have hbL : b ∉ L := fun ht ↦ hbW (by rw [hW]; exact Or.inr (hL ▸ ht))
  have he (t : ℝ) (ht : t ∉ Icc b a) : t ∈ W ↔ t ∈ L := by
    rw [hL,hW]
    refine ⟨fun ht' ↦ ht'.elim (fun ht'' ↦ False.elim (ht ?_)) id,Or.inr⟩
    rw [piece,Set.mem_Ico,H.win,H.win_tail] at ht''
    exact ⟨hb.le.trans ht''.1,ht''.2.le.trans ha.1⟩
  unfold W at haW hbW he
  unfold L at haL hbL he
  cases hside : e.side with
  | top =>
    rw [hside] at haW hbL he
    exact unbalanced hp hw.1 hf hne hc haW hbL he
  | bottom =>
    rw [hside] at haL hbW he
    exact (unbalanced hp hw.1 hf hne hc haL hbW (fun t ht ↦ (he t ht).symm)).symm

end Rank

end Hinge

end Prism
end PMix.Fixed
