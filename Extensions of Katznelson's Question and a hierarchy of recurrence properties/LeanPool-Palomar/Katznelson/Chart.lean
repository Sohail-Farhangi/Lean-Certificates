module
public import Katznelson.Kernels

/-! A cyclic chart on a filtered family of ordered faces. The rank is an integer in [1,r] and the anchor is constant on inclusions of equal rank. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {X : Type} {p r : ℕ} [NeZero p] {A : Cyclic X p} {B : ℕ → List X → Prop}

structure Filtration (A : Cyclic X p) (B : ℕ → List X → Prop) : Prop where
  inc : ∀ {i j l}, i ≤ j → B i l → B j l
  face : ∀ {i l l'}, B i l → List.Sublist l' l → B i l'
  inv : ∀ {i l}, B i l → ∀ t, B i (A.sh t l)
  contract : ∀ i, Contracts B i id
  base : ∃ x, B 0 [x]

structure Chart (A : Cyclic X p) (B : ℕ → List X → Prop) (r : ℕ) where
  b : List X → ZMod p
  rk : List X → ℕ
  bound : ∀ {l}, B r l → 0 < l.length → 1 ≤ rk l ∧ rk l ≤ r
  mono : ∀ {u l}, B r l → 0 < u.length → List.Sublist u l → rk u ≤ rk l
  same : ∀ {u l}, B r l → 0 < u.length → List.Sublist u l → rk u = rk l → b u = b l
  eqv : ∀ {l}, B r l → 0 < l.length → ∀ t, b (A.sh t l) = b l + t
  rank_inv : ∀ {l}, B r l → 0 < l.length → ∀ t, rk (A.sh t l) = rk l

namespace Chart
variable (C : Chart A B r)

def F : ℕ → Co X p
  | 0 => A.solve C.b 0 (fun _ => 1)
  | n+1 => A.solve C.b (n+1) (bd (F n))

theorem bottom {l : List X} (hl : B r l) (h : 0 < l.length) :
    A.op 0 (C.F 0) l = 1 := by
  rw [F]
  exact A.solve_even (by decide) (C.eqv hl h) (fun _ => 1) (by intro; exact sub_self _)

theorem relate (L : Filtration A B) (i : ℕ) {l : List X}
    (hl : B r l) (len : l.length = i+2) :
    A.op (i+1) (C.F (i+1)) l = bd (C.F i) l := by
  induction i generalizing l with
  | zero =>
    rw [F]
    apply A.solve_next _ (C.eqv hl (by omega))
    intro t
    rw [← A.bd_op,bd_congr (g:=fun _ => 1) (fun w hw ew =>
      C.bottom (L.face (L.inv hl t) hw) (by rw [Cyclic.sh_len,len] at ew; omega))]
    have e := A.sh_len t l
    generalize A.sh t l = v at e ⊢
    match v with
    | [] => rfl
    | [_] => simp at e; omega
    | [_,_] => simp [bd_cons,front]
    | _::_::_::_ => simp at e; omega
  | succ i ih =>
    rw [F]
    apply A.solve_next _ (C.eqv hl (by omega))
    intro t
    rw [← A.bd_op,bd_congr (g:=bd (C.F i)) (fun w hw ew =>
      ih (L.face (L.inv hl t) hw) (by rw [Cyclic.sh_len,len] at ew; omega)),bd_sq]
    rfl


theorem vanish (L : Filtration A B) (i : ℕ) {l : List X}
    (hl : B r l) (len : l.length = i+2) (rank : C.rk l ≤ i+1) :
    bd (C.F i) l = 0 := by
  induction i generalizing l with
  | zero =>
    rw [F,bd_congr (g:=fun _ => ∑ t, Cyclic.wt 0 (C.b l) t) ?_]
    · match l with
      | [] => rfl
      | [_] => simp at len
      | [_,_] => simp [bd_cons,front]
      | _::_::_::_ => simp at len
    intro w hw ew
    have k := (C.bound (L.face hl hw) (by omega)).1
    have q := C.mono hl (by omega : 0 < w.length) hw
    have f := C.same hl (by omega : 0 < w.length) hw (by omega)
    simp [Cyclic.solve,Cyclic.act_eval,f]
  | succ i ih =>
    rw [F,bd_congr (g:=A.act (Cyclic.wt (i+1) (C.b l)) (bd (C.F i))) ?_,A.bd_act,bd_sq]
    · simp [Cyclic.act_eval]
    intro w hw ew
    have z : 0 < w.length := by omega
    have q := C.mono hl z hw
    by_cases low : C.rk w ≤ i+1
    · have e (t : ZMod p) : bd (C.F i) (A.sh t w) = 0 :=
        ih (L.inv (L.face hl hw) t) (by rw [Cyclic.sh_len]; omega)
          (by rw [C.rank_inv (L.face hl hw) z]; exact low)
      rw [Cyclic.solve,A.act_zero _ _ _ e,A.act_zero _ _ _ e]
    rw [Cyclic.solve,C.same hl z hw (by omega)]

end Chart

end Katznelson.Hamming
end
