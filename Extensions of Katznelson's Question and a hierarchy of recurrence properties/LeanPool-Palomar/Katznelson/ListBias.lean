module
public import Katznelson.ListTerminal

/-! Translation of the three additive slots. The shift depends only on the roof, not on the current low residue or the quaternion samples. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Routing.Layout
variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}

namespace Roof
variable (R : Roof t) (b : Digits) (d : ℤ)

def step (K : Cut) (H : View) (i : ℕ) : Reading.Code :=
  K.z i + (H.w i : ZMod 5) • value K H i

def zOffset : Reading.Code :=
  (R.z.w t : ZMod 5) • value (R.K P A) (R.H P h) t +
    ∑ i ∈ Ico (t+1) R.n, step (R.K P A) (R.H P h) i

def tagOffset (A : Fleet) : Carry.Tags :=
  Carry.lowTag (V t) 1 (broad t) (R.z.w t) +
    Carry.highTag (Q A t) (P.answer t) (R.z.x t) +
    ∑ i ∈ Ico (t+1) R.n, ink P A (deck A) R.z i

def bias : Shift A t := (R.shadow h,R.zOffset P h,R.tagOffset P A)

def index (s : Shift A t) (x : Hand t) (e : Extra) := place (s - R.bias P h) x e

variable (s : Shift A t) (x : Hand t) (e : Extra)

theorem seated : R.Seated h (R.index P h s x e) s.1 x := by
  have hn := (unpack (s - R.bias P h) x e).1
  unfold index
  constructor <;> rw [hn]
  · rfl
  · rfl
  · intro; rfl
  · intro; rfl

theorem z_at :
    (R.part P b (R.index P h s x e) A).z t = s.2.1 - R.zOffset P h := by
  change ((layout A).atDigit R.n (R.mix b _) t).code = _
  rw [R.at_pivot,index,(unpack _ x e).1]
  rfl

theorem mark_at :
    (deck A).mark t ((R.mix b (R.index P h s x e)).d t) = s.2.2 - R.tagOffset P A := by
  rw [pivot]
  exact (unpack (s - R.bias P h) x e).2

end Roof

end Katznelson.Refresh
end
