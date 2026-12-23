module
public import Katznelson.Contracts

@[expose] public section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {X : Type} {p : ℕ}

structure Cyclic (X : Type) (p : ℕ) where
  S : ZMod p → X → X
  zeroS : ∀ x, S 0 x = x
  addS : ∀ a b x, S (a+b) x = S b (S a x)

theorem bd_sum {ι : Type} (s : Finset ι) (f : ι → Co X p) :
    bd (∑ t ∈ s, f t) = ∑ t ∈ s, bd (f t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using bd_sub (0 : Co X p) 0
  | @insert a s ha ih => rw [sum_insert ha,sum_insert ha,bd_add,ih]

namespace Cyclic
variable (A : Cyclic X p)
def sh (t : ZMod p) (l : List X) := l.map (A.S t)

@[simp] theorem sh_zero (l : List X) : A.sh 0 l = l := by
  simp [sh,show A.S 0 = id from funext A.zeroS]

@[simp] theorem sh_len (t : ZMod p) (l : List X) : (A.sh t l).length = l.length :=
  List.length_map _

theorem sh_add (t u : ZMod p) (l : List X) : A.sh (t+u) l = A.sh u (A.sh t l) := by
  simp [sh,List.map_map,show A.S (t+u) = A.S u ∘ A.S t from funext (A.addS t u)]

variable [NeZero p]
def N (f : Co X p) : Co X p := ∑ t, pull (A.S t) f
def D (f : Co X p) : Co X p := f - pull (A.S 1) f
def op (i : ℕ) (f : Co X p) : Co X p := if i%2 = 0 then A.N f else A.D f

theorem N_eval (f : Co X p) (l : List X) : A.N f l = ∑ t, f (A.sh t l) := by
  simp only [N,Finset.sum_apply,pull,sh]

omit [NeZero p] in
theorem D_eval (f : Co X p) (l : List X) : A.D f l = f l - f (A.sh 1 l) := rfl

theorem N_D (f : Co X p) : A.N (A.D f) = 0 := by
  funext l
  simp only [N_eval,D_eval,← sh_add,sum_sub_distrib,Pi.zero_apply,sub_eq_zero]
  exact (Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (fun t => f (A.sh t l))).symm

theorem D_N (f : Co X p) : A.D (A.N f) = 0 := by
  funext l
  simp only [D_eval,N_eval,← sh_add,Pi.zero_apply,sub_eq_zero]
  exact (Equiv.sum_comp (Equiv.addLeft (1 : ZMod p)) (fun t => f (A.sh t l))).symm


theorem op_op (i : ℕ) (f : Co X p) : A.op i (A.op (i+1) f) = 0 := by
  by_cases e : i%2 = 0
  · simp [op,e,show (i+1)%2 ≠ 0 by omega,N_D]
  · simp [op,e,show (i+1)%2 = 0 by omega,D_N]

theorem bd_op (i : ℕ) (f : Co X p) : bd (A.op i f) = A.op i (bd f) := by
  unfold op
  split
  · simp only [N,bd_sum,bd_pull]
  · simp only [D,bd_sub,bd_pull]

theorem op_sub (i : ℕ) (f g : Co X p) : A.op i (f-g) = A.op i f - A.op i g := by
  funext l
  unfold op
  split
  · simp only [N_eval,Pi.sub_apply,sum_sub_distrib]
  · simp only [D_eval,Pi.sub_apply]
    abel

theorem op_congr (i : ℕ) {l : List X} {f g : Co X p}
    (h : ∀ t, f (A.sh t l) = g (A.sh t l)) : A.op i f l = A.op i g l := by
  unfold op
  split
  · simp only [N_eval,h]
  · rw [D_eval,D_eval,h 1,show f l = g l by simpa using h 0]

theorem N_nil (f : Co X p) : A.N f [] = 0 := by
  simp [N_eval,sh,ZMod.card,nsmul_eq_mul]

end Cyclic

end Katznelson.Hamming
end
