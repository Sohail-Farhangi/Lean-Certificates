module

public import PCoeff.RankTower
public import PCoeff.RankSpacing
public import PCoeff.InkCount
public import PCoeff.EdgeRead

/-! # No intermediate orbit point in a short return interval -/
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


def Clear (p : Rows (Fin k)) (x : Fin k → ℝ) (U : List (Fin k)) (a b : ℝ) :=
  ∀ m : ℕ, 0 < m → m < U.length → (p.iet x)^[m] a ∉ Icc b a

theorem clear_tower (h : Walk p l q) (hp : p.Valid) (hx : ∀ i, 0 < x i) (hw : Widths l x X)
    (he : q.jump X w = -d) (hd : 0 ≤ d) (hl : 2*d < X w)
    (hf : follows p x U a (a-d)) (hv : vector U = product ℝ l *ᵥ Pi.single w 1) :
    Clear p x U a (a-d) := by
  have hX := (h.width_iff.mp hw).1
  let c := position q.top X w
  have hc : c ∈ piece q.top X w := ⟨le_rfl,lt_add_of_pos_right _ (hX _)⟩
  have hP := read_letter h hp hw hc
  unfold Rows.jump at he
  rw [(h.valid hp).iet_apply hX hc,he,← sub_eq_add_neg] at hP
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (itinerary_pos l w).ne'
  have hV : vector (itinerary l w) = vector U := by rw [transported,vector_one,hv]
  have hu : U.length = n+1 := by
    have hk : (U.length:ℝ) = (itinerary l w).length := by rw [← Ink.total,← Ink.total,hV]
    exact (Nat.cast_injective (R:=ℝ) hk).trans hn
  have hh : Same (names (itinerary l w) hn) (names U hu) := by
    apply same; rw [list_names,list_names,hV]
  have ht := spacing hp hx (deck_march hP hn) (deck_march hf hu)
    (deck_names hP hn) (deck_names hf hu) hh (tower_gap h hp hw hn) hd (by linarith)
  intro m hm hm' hmem
  let i : Fin (n+1) := ⟨m,by omega⟩
  have hi : i ≠ 0 := by exact fun hi ↦ hm.ne' (congrArg Fin.val hi)
  have hh' := ht i 0 hi
  change X w - d ≤ |(p.iet x)^[m] a - a| at hh'
  rw [abs_of_nonpos (sub_nonpos.mpr hmem.2)] at hh'
  linarith only [hh',hmem.1,hl]

end Rank

end Hinge

end Prism
end PMix.Fixed
