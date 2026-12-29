module
public import Covers.Rows

/-! Finite changes of controls act by commuting homeomorphisms. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Loom
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Eleven

variable (S : Loom)

variable {n m : ℕ} {a b : Deck}

theorem move_cont {Z : Type} [TopologicalSpace Z] {u : Z → Deck} {v : Z → S.Space}
    (hu : Continuous u) (hv : Continuous v) (he : ∀ z, FiniteAt n (u z)) :
    Continuous (fun z => S.act n (u z) (he z) (v z)) :=
  ((S.fold_cont n).comp
    ((hu.add hv.subtype_val.fst).prodMk hv.subtype_val.snd)).subtype_mk _

theorem minus (ha : FiniteAt n a) : FiniteAt n (-a) :=
  fun j hj => by rw [Pi.neg_apply,ha j hj,neg_zero]

theorem cancel {ha : FiniteAt n a} {hb : FiniteAt n b} (he : a + b = 0)
    (x : S.Space) : S.act n a ha (S.act n b hb x) = x := by
  apply S.coincide (n:=n)
  · rw [act_inp,act_inp,← add_assoc,he,zero_add]
  exact fun j hj => by rw [act_st _ _ hj,act_st _ _ hj]

def turn (n : ℕ) (a : Deck) (ha : FiniteAt n a) : Motion S.Space :=
  (⟨⟨S.act n a ha,S.act n (-a) (minus ha),
    S.cancel (neg_add_cancel a),S.cancel (add_neg_cancel a)⟩,
    S.move_cont continuous_const continuous_id (fun _ => ha),
    S.move_cont continuous_const continuous_id (fun _ => minus ha)⟩ : S.Space ≃ₜ S.Space)

theorem turn_add (ha : FiniteAt n a) (hb : FiniteAt m b) {k : ℕ} (he : FiniteAt k (a+b)) :
    S.turn k (a+b) he = S.turn n a ha * S.turn m b hb := by
  apply eq_of_home
  intro x
  change S.act k _ he x = S.act n a ha (S.act m b hb x)
  apply S.coincide (n:=n+m+k)
  · rw [act_inp,act_inp,act_inp,add_assoc]
  intro j hj
  rw [S.act_st _ (by omega : k ≤ j),S.act_st _ (by omega : n ≤ j),S.act_st _ (by omega : m ≤ j)]

@[simp] theorem turn_zero (h : FiniteAt n 0) : S.turn n 0 h = 1 := by
  apply eq_of_home
  intro x
  exact S.coincide (n:=n) (by change 0 + S.inp x = S.inp x; rw [zero_add])
    (fun j hj => S.act_st (ha:=h) x hj)

theorem turn_cont {Z : Type} [TopologicalSpace Z] {u : Z → Deck} (hu : Continuous u)
    (he : ∀ z, FiniteAt n (u z)) : Continuous (fun z => S.turn n (u z) (he z)) := by
  have h {v : Z → Deck} (hv : Continuous v) (e : ∀ z, FiniteAt n (v z)) :
      Continuous fun z => front (S.turn n (v z) (e z)) :=
    (⟨_,S.move_cont (hv.comp continuous_fst) continuous_snd
      (fun zx => e zx.1)⟩ : C(Z × S.Space,S.Space)).curry.continuous
  rw [emb.continuous_iff]
  exact (h hu he).prodMk (h hu.neg (fun z => minus (he z)))

end Katznelson.Eleven.Loom
end
