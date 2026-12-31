module

public import PCoeff.DescentApproach

/-! # Uniqueness of the preceding move off a tie -/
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

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

namespace Descent
variable {S : Finset (Fin k)} {R : Rows (Fin k) → (Fin k → ℝ) → Prop}

variable {D E : ℕ → ℝ} {W Z : ℕ → Fin k → ℝ}


def side (z : Fin k → ℝ) : Side := if 0 < ∑ i, z i then .bottom else .top

theorem Before.side_eq (h : Before p q e x z d u) (hz : ∑ i, z i ≠ 0) :
    e.side = side z := by
  have ht := (signed h.1 h.2.1.data.1 z).lose_tail
  cases hs : e.side
  · have hn : (∑ i, z i) ≤ 0 := by
      rw [← ht,hs,Rows.losing]
      exact neg_nonneg.mp (h.2.1.data.2.2 _)
    simp [side,hn.not_gt]
  have hn : 0 ≤ ∑ i, z i := by
    rw [← ht,hs,Rows.losing]
    exact h.2.1.data.2.1 _
  simp [side,lt_of_le_of_ne hn (Ne.symm hz)]

theorem Approach.next (h : Approach S q z D E W Z) (hne : S.Nonempty)
    (hz : ∑ i, z i ≠ 0) :
    ∃ p e, e.side = side z ∧ ∀ᶠ n in atTop, Before p q e (W n) (Z n) (D n) (E n) := by
  obtain ⟨i,hi⟩ := hne
  have hs : Tendsto (fun n ↦ ∑ i, Z n i) atTop (𝓝 (∑ i, z i)) :=
    (show Continuous (fun v : Fin k → ℝ ↦ ∑ i, v i) by fun_prop).continuousAt.tendsto.comp h.lim
  have ha : ∀ᶠ n in atTop, (∑ i, Z n i) ≠ 0 ∧ side (Z n) = side z := by
    rcases lt_or_gt_of_ne hz with hn|hn
    · filter_upwards [hs.eventually (gt_mem_nhds hn)] with n ht
      change (∑ i, Z n i) < 0 at ht
      exact ⟨ht.ne, by simp [side,ht.not_gt,hn.not_gt]⟩
    filter_upwards [hs.eventually (lt_mem_nhds hn)] with n ht
    change 0 < ∑ i, Z n i at ht
    exact ⟨ht.ne',by simp [side,ht,hn]⟩
  have hb : ∀ᶠ n in atTop, ∃ p e, e.side = side z ∧ Before p q e (W n) (Z n) (D n) (E n) := by
    filter_upwards [h.pos,h.legal,h.tight i hi (1/2) (by norm_num),ha] with n hd hl hw ht
    obtain ⟨p,e,he⟩ := hl.before (i:=i) (by linarith)
    exact ⟨p,e,(he.side_eq ht.1).trans ht.2,he⟩
  obtain ⟨_,p,e,he,hp⟩ := hb.exists
  refine ⟨p,e,he,?_⟩
  filter_upwards [hb] with n hn
  obtain ⟨p',e',he',hp'⟩ := hn
  obtain ⟨rfl,rfl⟩ := predecessor hp.1 hp'.1 (he.trans he'.symm)
  exact hp'

end Descent

end Strand

end Hinge

end Prism
end PMix.Fixed
