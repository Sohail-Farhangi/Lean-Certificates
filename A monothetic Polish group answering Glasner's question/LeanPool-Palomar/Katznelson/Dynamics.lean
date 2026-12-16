module

public import Katznelson.Character

/-! Compact metrizable systems and the finite-open-cover obstruction. -/
@[expose] public section
noncomputable section
namespace Katznelson
open Set

/-- A system is given by all its integer powers. The inverse power is part of
the data, and the group law forces it to be the genuine inverse. -/
structure System (X : Type) [TopologicalSpace X] where
  run : ℤ → X → X
  zero : ∀ x, run 0 x = x
  add : ∀ i j x, run (i + j) x = run i (run j x)
  cont : ∀ i, Continuous (run i)

namespace System
variable {X : Type} [TopologicalSpace X] (T : System X)

instance : CoeFun (System X) (fun _ => ℤ → X → X) := ⟨run⟩

@[simp] theorem cancel (i : ℤ) (x : X) : T (-i) (T i x) = x := by
  rw [← T.add, neg_add_cancel, T.zero]

@[simp] theorem cancel' (i : ℤ) (x : X) : T i (T (-i) x) = x := by
  rw [← T.add, add_neg_cancel, T.zero]

theorem commute (i j : ℤ) (x : X) : T i (T j x) = T j (T i x) := by
  rw [← T.add, add_comm, T.add]

def homeo (i : ℤ) : X ≃ₜ X where
  toFun := T i
  invFun := T (-i)
  left_inv := T.cancel i
  right_inv := T.cancel' i
  continuous_toFun := T.cont i
  continuous_invFun := T.cont (-i)

def Minimal : Prop :=
  ∀ x : X, ∀ U : Set X, IsOpen U → U.Nonempty → ∃ i, T i x ∈ U

def Invariant (A : Set X) : Prop :=
  ∀ i : ℤ, MapsTo (T i) A A

def Restricted (A : Set X) (ha : T.Invariant A) : System A where
  run i x := ⟨T i x,ha i x.property⟩
  zero x := Subtype.ext (T.zero x)
  add i j x := Subtype.ext (T.add i j x)
  cont i := ((T.cont i).comp continuous_subtype_val).subtype_mk _

def Returns (R : Set ℕ) (U : Set X) : Prop :=
  ∃ n ∈ R, 0 < n ∧ ∃ x ∈ U, T n x ∈ U

def Recurrent (R : Set ℕ) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → T.Returns R U

def Cover (q : ℕ) (U : Set X) : Prop :=
  ∃ a : Fin q → ℤ, ∀ x, ∃ i, T (a i) x ∈ U

variable {T} {R : Set ℕ} {q : ℕ}

theorem cover_return [Nonempty X] (hc : ¬ Colorable R q)
    (U : Fin q → Set X) (cov : ∀ x, ∃ j, x ∈ U j) :
    ∃ j, T.Returns R (U j) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  choose c h using fun k : ℤ => cov (T k x)
  by_contra hno
  apply hc
  refine ⟨c, fun n hn hpos i he => hno ⟨c i,n,hn,hpos,T i x,h i,?_⟩⟩
  rw [← T.add, add_comm]
  exact he ▸ h (i+n)

theorem cover_translate_return [Nonempty X] {U : Set X} (hc : ¬ Colorable R q)
    (cov : T.Cover q U) : T.Returns R U := by
  obtain ⟨a,ha⟩ := cov
  obtain ⟨j,n,hn,hp,x,hx,hy⟩ := cover_return (T := T) hc (fun j => T (a j) ⁻¹' U) ha
  exact ⟨n,hn,hp,T (a j) x,hx, by rw [T.commute]; exact hy⟩

theorem finite_cover [CompactSpace X] (hm : T.Minimal) {U : Set X}
    (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ F : Finset ℤ, ∀ x : X, ∃ j ∈ F, T j x ∈ U := by
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover
    (fun j => T j ⁻¹' U) (fun j => ho.preimage (T.cont j))
    (fun x _ => mem_iUnion.mpr (hm x U ho hne))
  refine ⟨F,fun x => ?_⟩
  obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp (hF (mem_univ x))
  exact ⟨j,hj,hx⟩

end System

def TopRec (R : Set ℕ) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [Nonempty X] (T : System X), T.Minimal → T.Recurrent R

theorem Colorable.mono {R : Set ℕ} {q r : ℕ} (h : Colorable R q) (hle : q ≤ r) :
    Colorable R r := by
  obtain ⟨c,hc⟩ := h
  exact ⟨fun x => Fin.castLE hle (c x),fun n hn hp i he =>
    hc n hn hp i (Fin.castLE_injective hle he)⟩

theorem Bohr.no_three {R : Set ℕ} (h : Bohr R) {q : ℕ} (hq : q ≤ 3) :
    ¬ Colorable R q :=
  fun hc => tests_not_colorable (h 1 (by decide) (1/3) (by norm_num))
    (by decide) (show 0 < 3 by decide) le_rfl (by norm_num) (hc.mono hq)

end Katznelson
end
