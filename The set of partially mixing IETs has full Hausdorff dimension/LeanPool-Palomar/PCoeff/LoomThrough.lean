module

public import PCoeff.LoomHigh

/-! # Equality of visits for a match starting beyond the entire induced base -/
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

namespace Thread
variable {e : Arrow (Fin k)} {C D : Fin k → List Bool} {y : Fin k → ℝ} {σ : Side}

open Rank
variable {α : Type} [Fintype α] {Y Z : α → ℝ} {F' : α → Fin k} {K : Fin k → List α} {m n : ℕ}

variable {P : Fin (n+1) → ℝ} {L : Fin (m+1) → ℝ} {I : Fin (n+1) → Fin k} {J : Fin (m+1) → Fin k}

variable {T : ℝ → ℝ}

variable {X : Fin k → ℝ} {M N : List (Arrow (Fin k))}


theorem through (hr : Standard r) (hs : Solitary r) (h : Reach r p)
    (hz : ∀ o, 0 < height p z o)
    (hl : Walk p l q) (hw : Widths l x X) (hj : q.jump X w = -d)
    (hd : 0 < d) (hwide : 2*d < X w)
    (ht : ∑ i, X i ≤ t) (ha : t ≤ position p.top x j) (hv : 0 < product ℝ l j w)
    (hu : U ≠ []) (hf : follows p x U t (t-d))
    (hk : height p (vector U - product ℝ l *ᵥ Pi.single w 1) = 0) :
    vector U = product ℝ l *ᵥ Pi.single w 1 := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (itinerary_pos l w).ne'
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_iff.mpr hu).ne'
  have hp := h.valid hr.1
  have hq := hl.valid hp
  have hX := (hl.width_iff.mp hw).1
  let L := deck (p.iet x) m t
  let c := position q.top X w
  have hg := tower_gap hl hp hw hn
  obtain ⟨s,⟨hs₀,hs₁⟩,⟨he,he'⟩,hvn⟩ := choice hg L hd hwide
  have hc : c+s ∈ piece q.top X w :=
    ⟨le_add_of_nonneg_right hs₀.le,add_lt_add_right (by linarith only [hs₁,hd]) _⟩
  have hc' : c+s+d ∈ piece q.top X w :=
    ⟨hc.1.trans (le_add_of_nonneg_right hd.le),by unfold c; linarith only [hs₁]⟩
  have ht₀ : c+s < t-d := lt_sub_iff_add_lt.mpr
    (((piece_subset_base hq.1 (fun i ↦ (hq.2.2 i).1) hX w hc').2).trans_le ht)
  have hP := read_letter hl hp hw hc
  unfold Rows.jump at hj
  rw [hq.iet_apply hX hc,hj,← sub_eq_add_neg] at hP
  have hs' := slide hl hp hw hn hc
  have hgap := move_gap hg s
  rw [← hs'] at he he' hvn hgap
  have hm' := deck_march hP hn
  have ho := out_empty hm' hd hvn (show deck (p.iet x) n (c+s) 0 < L 0-d from ht₀)
  have h₁ := high hl hp hw hn hc ha hv
  have hh := interlaced hr hs h hz hw.positive (deck_names hP hn) (deck_names hf hm)
    hm' (deck_march hf hm) hd hd hgap (by linarith) hvn ho he' he ⟨0,ht₀⟩ h₁ (by
      rw [list_names,list_names,transported,vector_one]
      change row p (_ - _) = _ at hk
      rw [map_sub,sub_eq_zero] at hk
      exact hk)
  rw [list_names,list_names,transported,vector_one] at hh
  exact hh.symm

end Thread

end Hinge

end Prism
end PMix.Fixed
