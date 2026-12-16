module
public import Katznelson.Reset

@[expose] public section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {p m K r : ℕ} [NeZero p]

def fiber (l : List (Wall m p)) (t : ZMod p) :=
  (faults l).filter fun a => a.2 = t

theorem small_fiber {l : List (Wall m p)} (h : fits r l) :
    ∃ t, (fiber l t).card ≤ 3*r/p := by
  by_contra! he
  have hsum : p * (3*r/p+1) ≤ (faults l).card := by
    rw [card_eq_sum_card_fiberwise (f:=Prod.snd) (t:=univ) (fun _ _ => mem_univ _)]
    simpa only [fiber,sum_const,card_univ,ZMod.card,smul_eq_mul] using
      (Finset.sum_le_sum (s:=univ) (fun t _ => Nat.succ_le_of_lt (he t)))
  have hp : 0 < p := NeZero.pos p
  exact (Nat.not_lt_of_le (hsum.trans h))
    (by rw [mul_comm p,← Nat.div_lt_iff_lt_mul hp]; omega)

abbrev Word (m p : ℕ) := Fin m → ZMod p

def arc (a : ZMod p) (d : ℕ) (x y : Word m p) : Prop :=
  #{i | y i - x i ≠ a} ≤ d

def word (a : ZMod p) (x : Wall m p) (t : ZMod p) : Word m p :=
  fun i => (x i t + t) * a

omit [NeZero p] in
theorem word_rotate (a g : ZMod p) (x : Wall m p) (t : ZMod p) :
    word a (rotate g x) t = word a x (t+g) := by
  funext i
  simp only [word,rotate]
  ring

theorem arc_fiber (a : ZMod p) {d : ℕ} {l : List (Wall m p)} {t : ZMod p}
    (h : (fiber l t).card ≤ d) {x y} (hx : x ∈ l) (hy : y ∈ l) :
    arc a d (word a x t) (word a y (t+1)) := by
  apply le_trans _ h
  apply card_le_card_of_injOn (fun i => (i,t))
  · intro i hi
    refine mem_filter.mpr ⟨fault_iff.mpr ⟨x,hx,y,hy,?_⟩,rfl⟩
    intro he
    apply (mem_filter.mp hi).2
    simp only [word,he]
    ring
  intro i _ j _ he
  exact congrArg Prod.fst he

end Katznelson.Hamming
end
