module

public import PCoeff.EdgeLast
public import PCoeff.EdgeMatch

/-! # Cycling the marked itinerary in a common branch -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}

variable {u w : List (Fin k)} {v : Fin k → ℝ}


theorem cycle_vector (w : List (Fin k)) (i : Fin k) :
    vector (w++[i]) = vector (i::w) := by
  rw [append_vector,cons_vector i w,add_comm]

theorem cycle (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (ha : a ∈ piece p.top x i) (hb : b ∈ piece p.top x i) :
    Match p x v a b ↔ Match p x v (p.iet x a) (p.iet x b) := by
  constructor
  · rintro ⟨w,hw,hf,hv⟩
    cases w with
    | nil => contradiction
    | cons j w =>
      rw [follows] at hf
      have he := piece_unique hx ha hf.1 (hp.2.2 i).1 (hp.2.2 j).1
      subst j
      refine ⟨w++[i],by simp,follow_add hf.2 ?_,by rw [cycle_vector]; exact hv⟩
      rw [follows,follows]; exact ⟨hb,rfl⟩
  rintro ⟨w,hw,hf,hv⟩
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton w j _ =>
    obtain ⟨c,hc,hj,he⟩ := take_last hf
    obtain ⟨hij,hb'⟩ := unique_pre hp hx hj hb he
    subst j; subst c
    refine ⟨i::w,List.cons_ne_nil _ _,?_,?_⟩
    · rw [follows]; exact ⟨ha,hc⟩
    rwa [cycle_vector] at hv

end Edge

end PMix.Fixed
