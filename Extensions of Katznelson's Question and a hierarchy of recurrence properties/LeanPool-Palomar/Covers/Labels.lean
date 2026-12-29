module
public import Covers.Edge
public import Covers.Bound29

/-! One set of integer distances, selected by directed comparisons. -/
@[expose] public section
noncomputable section
namespace Katznelson.Gears
open Finset Switches Routing
open scoped ENNReal

variable {r : Specs} {S : Set Profile} {P : Plan S} {A : Factory r}

structure Labels (P : Plan S) (A : Factory r) where
  L : ℕ → ℕ
  V : ∀ n i, (A (start n+i)).C.X → LabelAt P A n i → ℤ

namespace Labels
variable (h : Labels P A)
def num (s : Jump P A) := (h.L s.i:ℤ) +
    (h.V s.n s.i s.y s.w - h.V s.n s.i s.x s.v)

def record (s : Jump P A) : Record :=
  ⟨h.num s,s.i,s.l,s.bit,s.before⟩

def log (u : ℕ) : Archive :=
  ⟨ask,{a | ∃ s : Jump P A, s.u = u ∧ h.record s = a}⟩

def R := {n : ℕ | ∃ a d : Jump P A, a.Next d ∧ n = (h.num a - h.num d).natAbs}

theorem directed (hp : 0 ∉ h.R) : Eleven.Directed h.log h.R where
  same := fun _ => rfl
  repeatQ := repeats
  pos := hp
  follow := by
    rintro _ ⟨a,_,rfl⟩ ha
    let u := tag a.i a.l a.b
    refine ⟨u,max u (a.l+1),?_⟩
    rintro _ ⟨d,hd,rfl⟩ h1 hk hb
    change max u (a.l+1) ≤ d.i at h1
    obtain ⟨hu,hl⟩ := max_le_iff.mp h1
    exact ⟨a,d,⟨ha,hb,hl,hk,(d.id_block (hd.le.trans hu)).trans hd⟩,rfl⟩

end Labels

end Katznelson.Gears
end
