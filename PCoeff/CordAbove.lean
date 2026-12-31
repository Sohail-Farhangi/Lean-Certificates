module

public import PCoeff.CordInitial
public import PCoeff.CordExtract

/-! # Reducing a multiple return above the induced interval -/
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

variable {f g : α → ℝ} {φ : ℝ → ℝ} {D' : Finset α} {u : ℝ}

variable {B' : Fin (m+1) → ℝ} {δ : ℝ}


theorem reduce_above (hp : p.Valid)
    (hl : Walk p l q) (hw : Widths l x X) (hj : q.jump X w = -d)
    (hd : 0 < d) (hb : d ≤ b) (hwide : 2*b < X w)
    (ht : ∑ i, X i ≤ t) (ha : t ≤ position p.top x j) (hv : 0 < product ℝ l j w)
    (hu : U ≠ []) (hf : follows p x U t (t-b))
    (hk : height p (vector U - c • (product ℝ l *ᵥ Pi.single w 1)) = 0) :
    Match p x (product ℝ l *ᵥ Pi.single w 1) t (t-d) := by
  have hb' := hd.trans_le hb
  refine initial_match hp hw.positive hf ?_ ?_ hu
  · rw [(hl.width_iff.mp hw).2,transport_jump hl hp,dotProduct_single,mul_one,hj]
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (itinerary_pos l w).ne'
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_iff.mpr hu).ne'
  have hq := hl.valid hp
  have hX := (hl.width_iff.mp hw).1
  let L := deck (p.iet x) m t
  let u := position q.top X w
  have hg := tower_gap hl hp hw hn
  obtain ⟨s,⟨hs₀,hs₁⟩,⟨he,he'⟩,hvn⟩ := longer_choice hg L d hb' hwide
  have hc : u+s ∈ piece q.top X w :=
    ⟨le_add_of_nonneg_right hs₀.le,add_lt_add_right (by linarith only [hs₁,hb']) _⟩
  have hc' : u+s+b ∈ piece q.top X w :=
    ⟨hc.1.trans (le_add_of_nonneg_right hb'.le),by unfold u; linarith only [hs₁]⟩
  have ht₀ : u+s < t-b := lt_sub_iff_add_lt.mpr
    (((piece_subset_base hq.1 (fun i ↦ (hq.2.2 i).1) hX w hc').2).trans_le ht)
  have hP := read_letter hl hp hw hc
  unfold Rows.jump at hj
  rw [hq.iet_apply hX hc,hj,← sub_eq_add_neg] at hP
  have hs' := slide hl hp hw hn hc
  have hgap := move_gap hg s
  rw [← hs'] at he he' hvn hgap
  have hm' := deck_march hP hn
  have h₁ := high hl hp hw hn hc ha hv
  have hh := extract hp hw.positive (deck_names hP hn) (deck_names hf hm)
    hm' (deck_march hf hm) hd hb' hgap (by linarith only [hd,hb,hwide]) hvn he' he ht₀ h₁ (c:=c) (by
      rw [list_names,list_names,transported,vector_one]
      change row p (_ - _) = _ at hk
      rw [map_sub,map_smul,sub_eq_zero] at hk
      exact hk)
  rw [list_names,list_names,transported,vector_one] at hh
  exact hh

end Thread

end Hinge

end Prism
end PMix.Fixed
