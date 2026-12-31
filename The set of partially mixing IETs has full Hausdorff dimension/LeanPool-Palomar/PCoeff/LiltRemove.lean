module

public import PCoeff.LiltTurns

/-! # Cutting a forced prefix from a successful word -/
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

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


namespace Lilt
open Prism Harbor Traverse Traverse.Region PMix.Fixed.Order
variable {M N : ℕ} {g e E : ℝ} {B C : List (Fin k)}


theorem remove (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hi : p.jump x i = -g) (hg : 0 ≤ g)
    (ha : a ∈ piece p.top x i) (hb : a-n*g ∈ piece p.top x i)
    (hl : b < a-n*g+g) (hne : a-n*g ≠ b)
    (hm : Match p x f a b) :
    Match p x (f-vector (List.replicate n i)) (a-n*g) b := by
  have h (n : ℕ) (a : ℝ) (U : List (Fin k)) (hu : follows p x U a b)
      (ha : a ∈ piece p.top x i) (hb : a-n*g ∈ piece p.top x i)
      (hl : b < a-n*g+g) (hne : a-n*g ≠ b) :
      ∃ V, V ≠ [] ∧ follows p x V (a-n*g) b ∧ U = List.replicate n i ++ V := by
    induction n generalizing a U with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,sub_zero] at hne ⊢
      exact ⟨U,by rintro rfl; exact hne hu,hu,by simp⟩
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← sub_sub,sub_right_comm] at hb hl hne ⊢
      cases U with
      | nil =>
        change a = b at hu
        linarith only [hu,hl,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hg]
      | cons j U =>
        rw [follows] at hu
        obtain rfl := piece_unique hx ha hu.1 (hp.2.2 i).1 (hp.2.2 j).1
        have hv := hu.2
        rw [hp.iet_apply hx ha,show position p.bottom x i-position p.top x i = -g from hi,
          ← sub_eq_add_neg] at hv
        obtain ⟨V,hv₀,hv₁,rfl⟩ := ih _ _ hv
          ⟨hb.1.trans (sub_le_self _ (by positivity)),(sub_le_self _ hg).trans_lt ha.2⟩ hb hl hne
        exact ⟨V,hv₀,hv₁,by rw [List.replicate_succ,List.cons_append]⟩
  obtain ⟨U,_,hu,hf⟩ := hm
  obtain ⟨V,h₀,h₁,rfl⟩ := h n a U hu ha hb hl hne
  exact ⟨V,h₀,h₁,by rw [append_vector] at hf; rw [show vector V -
    (f - vector (List.replicate n i)) = vector (List.replicate n i)+vector V-f by abel]; exact hf⟩

end Lilt
end RankBand
end PMix.Fixed
