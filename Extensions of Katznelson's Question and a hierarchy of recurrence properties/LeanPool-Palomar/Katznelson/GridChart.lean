module
public import NilBohr.MalcevCoordinates

@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Function Multiplicative NilBohr NilBohr.NilSystems.Components NilBohr.Malcev

variable {n : ℕ} {G : Type} [Group G] [TopologicalSpace G] {Γ : Subgroup G}

abbrev Vec (n : ℕ) := Fin n → ℝ

def Grid {I : Type} (v : I → ℝ) := ∀ i, ∃ z : ℤ, v i = z

structure GridChart (Γ : Subgroup G) (n : ℕ) where
  e : G ≃ₜ Vec n
  lattice : ∀ x, x ∈ Γ ↔ Grid (e x)
  back : Poly e.symm
  forward : ∀ (A : Type) [AddCommMonoid A] (f : A → G), Poly f →
    ∀ i, Poly (fun x => ofAdd (e (f x) i))

def point (Γ : Subgroup G) [Subsingleton G] : GridChart Γ 0 :=
  let e : G ≃ₜ Vec 0 :=
    { toFun := fun _ => 0
      invFun := fun _ => 1
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  { e := e
    lattice := fun x => ⟨fun _ i => Fin.elim0 i,fun _ => by
      rw [Subsingleton.elim x 1]; exact Γ.one_mem⟩
    back := ⟨0,fun _ => rfl⟩
    forward := fun _ _ _ _ i => Fin.elim0 i }

def cons (t : ℝ) (x : Vec n) : Vec (n+1) := Fin.cons t x

theorem cons_cont {X : Type} [TopologicalSpace X] {t : X → ℝ} {f : X → Vec n}
    (ht : Continuous t) (hf : Continuous f) : Continuous (fun x => cons (t x) (f x)) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => simpa only [cons,Fin.cons_zero] using ht
  | succ i => exact (continuous_apply i).comp hf

def tail (n : ℕ) : Vec (n+1) →+ Vec n :=
  { toFun := fun v i => v i.succ
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

def head (n : ℕ) : Vec (n+1) →+ ℝ :=
  { toFun := fun v => v 0
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

theorem grid_cons {t : ℝ} {x : Vec n} :
    Grid (cons t x) ↔ (∃ z : ℤ, t = z) ∧ Grid x := by
  constructor
  · intro h
    exact ⟨h 0,fun i => h i.succ⟩
  rintro ⟨h,k⟩ i
  cases i using Fin.cases with
  | zero => exact h
  | succ i => exact k i

end Katznelson.Flag
end
