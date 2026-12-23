module
public import Witness.Transport
public import Witness.Regular
/-! A finite move inside a tower persists on every higher tower. -/
@[expose] public section
noncomputable section
namespace Witness.Tower.Plan
open Filter MeasureTheory
variable {X : Type*} [MeasurableSpace X] {C : Clock X} (B : Plan C)

/-- The time is n. The realizing translation on the original
odometer is g. At level j this move stays in the tower. -/
structure Link (j : ℕ) (n : ZZ) (x : X) (g : ZZ) : Prop where
  source : B.level j x + 1 < C.P j
  target : B.level j (C.R.act g x) + 1 < C.P j
  offset : (B.level j (C.R.act g x) : ℤ) = B.level j x + n.toAdd
  exact_move : C.jump j x (C.read j (C.R.act g x)) = g

variable {B} {j k : ℕ} {n g g' : ZZ} {x : X}

theorem Link.unique (h : B.Link j n x g) (h' : B.Link j n x g') : g = g' := by
  have he : B.level j (C.R.act g x) = B.level j (C.R.act g' x) := by
    exact_mod_cast h.offset.trans h'.offset.symm
  have hr := congrArg (B.A j).back he
  rw [B.raw,B.raw] at hr
  exact h.exact_move.symm.trans ((congrArg (C.jump j x) hr).trans h'.exact_move)

theorem Link.digit (h : B.Link j n x g) (hk : j ≤ k) :
    C.digit k (C.R.act g x) = C.digit k x := by
  have e := C.untouched (C.bound j (C.R.act g x)) hk x
  rwa [h.exact_move] at e

theorem Link.succ (h : B.Link j n x g) : B.Link (j+1) n x g := by
  constructor
  · rw [B.stack h.source]
    exact ((B.E j).level_lt (C.digit_lt j x) h.source).trans_eq (C.factor j)
  · rw [B.stack h.target]
    exact ((B.E j).level_lt (C.digit_lt j _) h.target).trans_eq (C.factor j)
  · rw [B.stack h.target,B.stack h.source,h.digit le_rfl,Nat.cast_add,Nat.cast_add,h.offset,
      add_assoc]
  · have e := C.extend_jump (C.bound j (C.R.act g x)) x
    rwa [h.exact_move] at e

theorem Link.up (h : B.Link j n x g) (hk : j ≤ k) : B.Link k n x g := by
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.succ

theorem link_exists (B : Plan C) {j : ℕ} {n : ZZ} {x : X}
    (hx : B.level j x + 1 < C.P j) (lo : 0 ≤ (B.level j x : ℤ) + n.toAdd)
    (hi : (B.level j x : ℤ) + n.toAdd + 1 < C.P j) : ∃ g, B.Link j n x g := by
  let l := ((B.level j x : ℤ) + n.toAdd).toNat
  have hl : l + 1 < C.P j := by unfold l; omega
  have hlt : l < C.P j := by omega
  let g := C.jump j x ((B.A j).back l)
  have he : C.read j (C.R.act g x) = (B.A j).back l :=
    C.edited ((B.A j).back_lt hlt) _
  have hu : B.level j (C.R.act g x) = l := by rw [level,he,(B.A j).right hlt]
  refine ⟨g,hx,by rw [hu]; exact hl,by rw [hu]; exact Int.toNat_of_nonneg lo,?_⟩
  rw [he]
end Witness.Tower.Plan
