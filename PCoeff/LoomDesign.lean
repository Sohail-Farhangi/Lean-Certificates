module

public import PCoeff.LoomBraid
public import PCoeff.LoomTally

/-! # From two lists of endpoints and their slots to a fitting family -/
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

open Prism.Hinge.Strand Matrix
variable {P W : List (Fin k)}

namespace PrismPair
variable {L J : ℝ}

open scoped Classical
variable {P Q : Span} {D E R : Finset Span}

namespace Loom
variable {A B C F G : Finset ℝ} {q q' o o' : ℝ → ℝ} {ξ η : ℝ → List ℝ}
  {X Y Z H : List ℝ}


structure Design (p : Rows (Fin k)) (x : Fin k → ℝ) (hx : ∀ i, 0 < x i)
    (P Q : Span) (m n : ℕ) (L c : ℝ) (A B : Finset ℝ) (q : ℝ → ℝ) : Prop where
  legal : Legal A B q
  closed : Closed A B
  fst : Fresh P A B
  snd : Fresh Q A B
  low : ∀ a ∈ A, 0 ≤ a
  high : ∀ b ∈ B, b ≤ L
  left : ∀ t, 0 < t → tally A t = c + coreRank (p.iet x) n P.lo t
  right : ∀ t, t ≤ L → tally B t = coreRank (p.iet x) m P.hi t
  avoids : ∀ i, hub p x i ∉ insert P.hi B
  center : L/2 ∉ B
  ties : ∀ i, Braided (branch p x hx i) (p.jump x i) P Q A B q

variable {hx : ∀ i, 0 < x i}

theorem Design.realize (h : Design p x hx P Q m n L c A B q) :
    ∃ R : Finset Span, Fit p x hx P Q m n L c R := by
  obtain ⟨ξ,o,hr⟩ := h.legal.record
  obtain ⟨R,hR⟩ := hr.manifest
  have ha := h.legal.apart
  refine ⟨R,fun hp ↦ h.fst.hi (Finset.mem_union_right _ (hR.ends P hp).1),
    fun hq ↦ h.snd.hi (Finset.mem_union_right _ (hR.ends Q hq).1),?_,⟨?_,?_⟩,?_,?_,?_⟩
  · intro O ho
    exact ⟨h.low _ (hR.start hr ha h.closed ho),h.high _ (hR.ends _ ho).1⟩
  · intro t ht
    exact (hR.lows hr ha h.closed t).trans (h.left t ht)
  · intro t ht
    exact (hR.highs t).trans (h.right t ht)
  · intro i O ho he
    apply h.avoids i
    rw [he]
    rcases Finset.mem_insert.mp ho with rfl|ho
    · exact Finset.mem_insert_self ..
    exact Finset.mem_insert_of_mem (hR.ends _ ho).1
  · intro O ho he
    apply h.center
    rw [he]
    exact (hR.ends _ ho).1
  exact fun i ↦ (h.ties i).align hr ha h.closed hR h.fst h.snd

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
