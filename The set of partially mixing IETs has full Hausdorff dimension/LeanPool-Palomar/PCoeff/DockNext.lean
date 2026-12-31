module

public import PCoeff.DockDisjoint

/-! # Choosing the first later split along a lifted trajectory -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Dock
open PMix.Rauzy Return PMix.Marker Suspend Radial Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {A J l v t b : List (Arrow (Fin k))} {x y z : Space k}
  {g : Gaps r A J} {F G : Set (Space k × Space k)}


structure Next (r : Rows (Fin k)) (A J : List (Arrow (Fin k)))
    (p : Rows (Fin k)) (x z : Space k) (v : List (Arrow (Fin k))) : Prop where
  walk : Walk p v r
  live : v ≠ []
  front : x ∈ raw (v++J)
  rear : undo v z ∈ past r A

structure Earliest (r : Rows (Fin k)) (A J : List (Arrow (Fin k)))
    (p : Rows (Fin k)) (x z : Space k) (v : List (Arrow (Fin k))) : Prop extends
    Next r A J p x z v where
  first : ∀ l, Next r A J p x z l → v.length ≤ l.length

theorem earliest (h : ∃ v, Next r A J p x z v) :
    ∃ v, Earliest r A J p x z v := by
  have he : ∃ n, ∃ v, Next r A J p x z v ∧ v.length = n := by
    obtain ⟨v,hv⟩ := h
    exact ⟨_,v,hv,rfl⟩
  obtain ⟨v,hv,hh⟩ := Nat.find_spec he
  exact ⟨v,hv,fun l hl ↦ hh.trans_le (Nat.find_min' he ⟨l,hl,rfl⟩)⟩

theorem past_join (h : Walk p v r) (z : Space k) :
    undo v z ∈ past q (l++v) ↔ z ∈ past q l := by
  simp only [past,mem_ofPred_eq,product_append,← mulVec_mulVec,cancel h]

theorem past_now (h : Walk p v r) (hz : z ∈ interior (Suspend.cone p)) :
    undo v z ∈ past p v := by
  change product ℝ v *ᵥ undo v z ∈ interior (Suspend.cone p)
  rwa [cancel h]

end Dock
end PMix.Fixed
