module
public import IET.ChartShrink

/-! # Both winner types at either end -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace IET.Chart
noncomputable section
open scoped Classical

variable {ι : Type} [Fintype ι] {L : Layout ι} {a b : ι} {left : Bool}

namespace Step

theorem top (L : Layout ι) : Row unitBase L.w L.x :=
  ⟨fun i => by simpa [unitBase] using L.domain i, L.disjoint⟩

theorem bot (L : Layout ι) : Row unitBase L.w L.y :=
  ⟨fun i => by simpa [unitBase] using L.target i, L.disjoint_image⟩

theorem shorter (L : Layout ι) (a b : ι) (ht : L.w b < L.w a) : L.w b < 1 :=
  ht.trans_le (by linarith [(L.domain a).1,(L.domain a).2])

def subbase (L : Layout ι) (left : Bool) (a b : ι) (ht : L.w b < L.w a) : Base :=
  trim left (L.w b) (L.pos b) (shorter L a b ht)

def topWins (ht : L.w b < L.w a)
    (hx : Ends left (L.x a) (L.w a)) (hy : Ends left (L.y b) (L.w b)) :
    Raw (subbase L left a b ht) ι where
  x := shrink L.x L.w left a b
  y := splitAt L.y L.w left a b
  w := cut L.w a b
  pos := cut_pos L.pos ht
  sum := cut_sum L.sum a b
  top := shrunken L.pos (shorter L a b ht) ht (top L) hx
  bot := split_row L.pos (shorter L a b ht) ht (bot L) hy

def botWins (ht : L.w b < L.w a)
    (hx : Ends left (L.x b) (L.w b)) (hy : Ends left (L.y a) (L.w a)) :
    Raw (subbase L left a b ht) ι where
  x := splitAt L.x L.w left a b
  y := shrink L.y L.w left a b
  w := cut L.w a b
  pos := cut_pos L.pos ht
  sum := cut_sum L.sum a b
  top := split_row L.pos (shorter L a b ht) ht (top L) hx
  bot := shrunken L.pos (shorter L a b ht) ht (bot L) hy

theorem stay {C : Base} {i : ι} (Q : Raw C ι)
    (hx : Q.x i = shrink L.x L.w left a b i) (hy : Q.y i = shrink L.y L.w left a b i)
    (hw : Q.w i = cut L.w a b i) :
    Walk L C (Q.layout.openCell i) 0 [i] ∧ cost L.shift [i] = C.a * Q.layout.shift i := by
  constructor
  · apply Walk.single
    intro z hz
    rw [add_zero]
    have hh := Q.mem hz
    rw [hx,hw] at hh
    exact sub_shrink L.pos left L.x a b i hh
  rw [Q.shift,hx,hy]
  simp only [cost_cons,cost_nil, add_zero,Layout.shift,shrink]
  split <;> ring

theorem align {x y w v : ℝ} (hx : Ends left x w) (hy : Ends left y v) :
    y = x + offset left w v := by
  cases left <;> simp [Ends,offset] at hx hy ⊢ <;> linarith

end Step
end
end IET.Chart
