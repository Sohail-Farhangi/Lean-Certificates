module
public import Katznelson.RouteMask
public import Katznelson.RouteLow

/-! An integer record from each pair of arcs. D is the place value immediately before the low digit at the rank. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

variable {S : Set Profile} {P : Plan S} {A : Fleet}

def Q (A : Fleet) (t : ℕ) := Dial.width (Packet A t)

structure Hop (P : Plan S) (A : Fleet) where
  n : ℕ
  i : ℕ
  lt : i < n
  x : (A (start n+i)).C.X
  y : (A (start n+i)).C.X
  v : Label P A n i
  w : Label P A n i
  edge : (A (start n+i)).C.G x y
  link : side P A n i v w

namespace Hop
variable (r : Hop P A)

abbrev l := start r.n + r.i
abbrev a := P.p r.n (ask r.i)

theorem before : r.i < r.l := by
  have := r.lt
  have := reach r.n
  unfold l; omega

def low := shift r.i r.a r.v.1 r.w.1
def src : Packet A r.l := packet P A r.x r.v
def dst : Packet A r.l := packet P A r.y r.w
def high (h : Ready A) := (h.dial r.l).code r.dst - (h.dial r.l).code r.src

theorem valid_low : 100*(|r.low|+1) < (V r.i:ℤ) ∧
    (if r.a then 20*(broad r.i:ℤ)+1 < |r.low|
      else 20*1+1 < |r.low| ∧ |r.low|+1 ≤ broad r.i) :=
  safe r.a (unequal P A r.n r.i r.link)

theorem valid_high (h : Ready A) : 128 ≤ |r.high h| ∧
    100*(|r.high h|+1) < (Q A r.l:ℤ) := by
  apply (h.dial r.l).size
  intro he
  have hxy : r.x = r.y := congrArg Prod.fst he
  exact (A r.l).C.loopless _ (hxy ▸ r.edge)

def record (h : Ready A) (D : ℕ → ℕ) : Record :=
  ⟨(D r.i:ℤ) * r.low + D r.l * ((V r.l:ℤ) * r.high h),r.i,r.l,r.a,r.before⟩

end Hop

def archive (P : Plan S) (h : Ready A) (D : ℕ → ℕ) : Archive :=
  ⟨ask,Set.range (fun r : Hop P A => r.record h D)⟩

theorem repeated (h : Ready A) (D : ℕ → ℕ) : (archive P h D).Repeats := repeats

end Katznelson.Routing
end
