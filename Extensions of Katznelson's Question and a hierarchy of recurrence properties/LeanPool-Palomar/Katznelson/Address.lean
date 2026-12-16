module
public import Katznelson.Signal

/-! Concrete addresses. Separate X-coordinates are used for indices
of the random array and Y-coordinates for the phase of each read. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset

namespace Moduli
variable {n M : ℕ} (A : Moduli n M)

abbrev Key := Fin n × (Σ l : Fin M, ∀ i : Fin n, ZMod (A.p (.inl (l,i,false))))

def lookupKey (i : Fin n) (x : A.V) (d : Fin n → ℤ) (l : Fin M) : A.Key :=
  (i,⟨l,fun j => if j.val ≤ i.val then x l (j,false) - d j else 0⟩)

def push (s : ℕ) (j : Fin n) : A.V := fun l u => if u.2 then
  (tuning (A.p (.inl (l,u))) s (later (some j) u.1.val) : ℤ) else
  (lead (some j) u.1:ℤ)

def watch (l : Fin M) (i : Fin n) : A.D l →+ ZMod (A.p (.inl (l,i,false))) :=
  ⟨⟨fun u => u (i,false),rfl⟩,by intros; rfl⟩

def coeff (i : Fin n) (x : A.V) (l : Fin M) := signal (x l (i,true))

theorem same_key {k i : Fin n} {x y : A.V} {d d' : Fin n → ℤ} {l l' : Fin M}
    (h : A.lookupKey k x d l = A.lookupKey i y d' l') :
    l = l' ∧ k = i ∧ ∀ j : Fin n, j.val ≤ k.val →
      A.watch l j (x l) - (d j:ℤ) = A.watch l j (y l) - (d' j:ℤ) := by
  have h₁ : l = l' := congrArg (fun v : A.Key => v.2.1) h
  have h₂ : k = i := congrArg Prod.fst h
  subst l' i
  refine ⟨rfl,rfl,fun j hj => ?_⟩
  have h₃ := eq_of_heq (Sigma.mk.inj (Prod.mk.inj h).2).2
  change x l (j,false) - (d j:ℤ) = y l (j,false) - (d' j:ℤ)
  simpa only [ite_eq_left hj] using congrFun h₃ j

theorem move_key (s : ℕ) (i j : Fin n) (x : A.V) (d d' : Fin n → ℤ)
    (h : ∀ u : Fin n, u.val ≤ i.val → d' u = d u + lead (some j) u) (l : Fin M) :
    A.lookupKey i (x+A.push s j) d' l = A.lookupKey i x d l := by
  unfold lookupKey
  congr 2
  funext u
  by_cases hu : u.val ≤ i.val
  · simp [hu,h u hu,push]
  simp [hu]

def rows (hM : Real.pi ≤ M) (s : ℕ) : Rows n M s where
  D := A.D
  add := fun _ => inferInstance
  fd := fun _ => inferInstance
  cheap := A.cheap
  push := A.push s
  K := A.Key
  fk := inferInstance
  key := A.lookupKey
  c := A.coeff
  unit := fun _ _ _ => signal_unit _
  stable := by intro i x y d l h; simp [lookupKey,coeff,h]
  translate := A.move_key s
  phase := by
    intro i j x l
    exact signal_move (A.spec (.inl (l,i,true))).2.1 hM s (later (some j) i.val) (x l (i,true))
  p := fun l i => A.p (.inl (l,i,false))
  large := fun _ _ => (A.spec _).2.1
  addr := A.watch
  increment := fun _ _ _ => rfl
  read := fun _ _ _ _ _ _ _ _ h => A.same_key h

end Moduli

end Katznelson.FiniteRotation
end
