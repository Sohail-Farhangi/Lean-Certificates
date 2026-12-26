module
public import IET.ChartPair

/-! # Both winner types at either end -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace IET.Chart
noncomputable section
open scoped Classical

variable {ι : Type} [Fintype ι] {L : Layout ι} {a b : ι} {left : Bool}

namespace Step


def words (top : Bool) (a b i : ι) : List ι :=
  if i = b then (if top then [b,a] else [a,b]) else [i]

theorem top_walk (ht : L.w b < L.w a)
    (hx : Ends left (L.x a) (L.w a)) (hy : Ends left (L.y b) (L.w b)) (i : ι) :
    let Q := topWins ht hx hy
    let C := subbase L left a b ht
    Walk L C (Q.layout.openCell i) 0 (words true a b i) ∧
      cost L.shift (words true a b i) = C.a * Q.layout.shift i := by
  by_cases hi : i = b
  · subst i
    simpa only [words,ite_true] using top_pair ht hx hy
  simp only [words,ite_eq_right hi]
  exact stay (L := L) (a := a) (b := b) (left := left) (topWins ht hx hy) rfl
    (by simp [topWins,splitAt,hi]) rfl

theorem bot_walk (ht : L.w b < L.w a)
    (hx : Ends left (L.x b) (L.w b)) (hy : Ends left (L.y a) (L.w a)) (i : ι) :
    let Q := botWins ht hx hy
    let C := subbase L left a b ht
    Walk L C (Q.layout.openCell i) 0 (words false a b i) ∧
      cost L.shift (words false a b i) = C.a * Q.layout.shift i := by
  by_cases hi : i = b
  · subst i
    simpa only [words,ite_true,Bool.false_eq_true,ite_false] using bot_pair ht hx hy
  simp only [words,ite_eq_right hi]
  exact stay (L := L) (a := a) (b := b) (left := left) (botWins ht hx hy)
    (by simp [botWins,splitAt,hi]) rfl rfl

def top_step (ht : L.w b < L.w a)
    (hx : Ends left (L.x a) (L.w a)) (hy : Ends left (L.y b) (L.w b)) :
    Induction L (topWins ht hx hy).layout (subbase L left a b ht) :=
  ⟨words true a b,fun i => (top_walk ht hx hy i).1,fun i => (top_walk ht hx hy i).2⟩

def bot_step (ht : L.w b < L.w a)
    (hx : Ends left (L.x b) (L.w b)) (hy : Ends left (L.y a) (L.w a)) :
    Induction L (botWins ht hx hy).layout (subbase L left a b ht) :=
  ⟨words false a b,fun i => (bot_walk ht hx hy i).1,fun i => (bot_walk ht hx hy i).2⟩

theorem counts (ht : L.w b < L.w a) (top : Bool) (i : ι) :
    ∑ j, ((words top a b j).count i : ℝ) * cut L.w a b j = L.w i := by
  have hab : b ≠ a := fun e => ht.ne (congrArg L.w e)
  have he (j : ι) : ((words top a b j).count i : ℝ) * cut L.w a b j =
      (if j = i then cut L.w a b i else 0) + (if j = b then (if i = a then L.w b else 0) else 0) := by
    by_cases hj : j = b
    · subst j
      by_cases h : i = a
      · subst i
        cases top <;> simp [words,cut,hab,hab.symm]
      by_cases hh : i = b
      · subst i
        cases top <;> simp [words,cut,hab,hab.symm]
      cases top <;> simp [words,h,Ne.symm h,Ne.symm hh]
    by_cases h : j = i
    · subst j; simp [words,hj]
    simp [words,hj,h]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp [cut]
  split <;> ring

end Step
end
end IET.Chart
