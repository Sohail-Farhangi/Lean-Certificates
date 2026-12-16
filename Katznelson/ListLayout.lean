module
public import Katznelson.ListSuffix
public import Katznelson.RoutePicture

/-! Actual rank tables and randomizing digits. The full index set, including multiplicities, is in bijection with shifts, draws and unused padding. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

def table (t : ℕ) : Mesh t := Classical.choice (possible t)

abbrev Hand (t : ℕ) := (table t).Draw
abbrev Data (A : Fleet) (t : ℕ) := (Prior A t × Reading.Code) × Hand t
abbrev Shift (A : Fleet) (t : ℕ) := Prior A t × Reading.Code × Carry.Tags
abbrev Extra := Fin 101 × Gray.key.R

abbrev deck (A : Fleet) : Deck where
  F t := Gray.radix (Data A t)
  long t := Gray.big (Data A t)
  mark t := Gray.mark (Data A t)
  slow t := Gray.quiet (Data A t)

def unitH {t : ℕ} (x : Hand t) (a : Bool) (i j : ℕ) :=
  if hi : i < t then
    if hj : j < q i then
      (table t).pick x (.inr (a,⟨⟨i,hi⟩,⟨j,hj⟩⟩))
    else 1
  else 1

def noiseAt {A : Fleet} {t : ℕ} (d : Data A t) : Noise A t where
  earlier := d.1.1
  code := d.1.2
  c a := (table t).pick d.2 (.inl (a,true))
  g a := (table t).pick d.2 (.inl (a,false))
  h := unitH d.2

def layout (A : Fleet) : Layout A where
  deck := deck A
  noise t i := noiseAt (Gray.data (Data A t) i)

variable {A : Fleet} {t : ℕ}

def shuffle (A : Fleet) (t : ℕ) :
    Shift A t × Hand t × Extra ≃ (Data A t × Fin 101) × Carry.Tags × Gray.key.R where
  toFun w := ((((w.1.1,w.1.2.1),w.2.1),w.2.2.1),w.1.2.2,w.2.2.2)
  invFun z := ((z.1.1.1.1,z.1.1.1.2,z.2.1),z.1.1.2,z.1.2,z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def pack (A : Fleet) (t : ℕ) :
    Shift A t × Hand t × Extra ≃ Fin ((deck A).F t) :=
  (shuffle A t).trans (Gray.grid (Data A t)).symm

def place (s : Shift A t) (x : Hand t) (e : Extra) : ℤ := (pack A t (s,x,e)).val

theorem unpack (s : Shift A t) (x : Hand t) (e : Extra) :
    (layout A).noise t (place s x e) = noiseAt ((s.1,s.2.1),x) ∧
    (deck A).mark t (place s x e) = s.2.2 := by
  change noiseAt (Gray.data (Data A t) _) = _ ∧ Gray.mark (Data A t) _ = _
  unfold Gray.data Gray.mark place pack
  simp only [Gray.inverse,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact ⟨rfl,rfl⟩

end Katznelson.Refresh
end
