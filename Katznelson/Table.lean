module
public import Katznelson.Sample
public import Katznelson.Item

@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Function Multiplicative NilBohr NilBohr.NilSystems NilBohr.NilSystems.Components NilBohr.Alweiss

open scoped Topology Manifold ContDiff
open NilBohr.Malcev
/-- A copy of one of the lifted systems, indexed by the size of its
coordinate chart so that the sample tables have a fixed type. -/
structure View (n : ℕ) where
  M : Nilrotation
  D : Frame M
  C : GridChart D.lattice n

namespace View
variable {n : ℕ} (V : View n)

abbrev Input (n : ℕ) := (Fin 3 × Fin n) → ℝ

def arg (i : Fin 3) : Input n →+ Vec n :=
  { toFun := fun t j => t (i,j)
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

def val (i : Fin 3) (x : Input n) := V.C.e.symm (arg i x)

def rule (x : Input n) : Vec n :=
  V.C.e (V.val 0 x * V.D.φ (V.val 1 x) * V.val 2 x)

def start : Vec n := V.C.e 1

def coord (i : Fin n) (x : Input n) := ofAdd (V.rule x i)

theorem poly (i : Fin n) : Poly (V.coord i) :=
  V.C.forward _ _
    (((V.C.back.comp (arg 0)).mul ((V.C.back.comp (arg 1)).map V.D.φ)).mul
      (V.C.back.comp (arg 2))) i

theorem continuous_val (i : Fin 3) : Continuous (V.val i) :=
  V.C.e.symm.continuous.comp (continuous_pi fun j => continuous_apply (i,j))

theorem continuous_coord (i : Fin n) : Continuous (V.coord i) :=
  continuous_ofAdd.comp ((continuous_apply i).comp (V.C.e.continuous.comp
    (((V.continuous_val 0).mul (V.D.hφ.comp (V.continuous_val 1))).mul
      (V.continuous_val 2))))

theorem stable (x : V.D.G) (hx : x ∈ V.D.lattice) : V.D.φ x ∈ V.D.lattice := by
  change V.D.p (V.D.φ x) ∈ V.M.Γ
  rw [V.D.rule]
  exact V.M.Γ.mul_mem (V.M.Γ.mul_mem V.D.hb hx) (V.M.Γ.inv_mem V.D.hb)

theorem on_grid {x : Input n} (h : Grid x) : Grid (V.rule x) := by
  have hm (i : Fin 3) : V.val i x ∈ V.D.lattice := by
    rw [V.C.lattice,val,V.C.e.apply_symm_apply]
    exact fun j => h (i,j)
  exact (V.C.lattice _).mp
    (V.D.lattice.mul_mem (V.D.lattice.mul_mem (hm 0) (V.stable _ (hm 1))) (hm 2))

theorem start_grid : Grid V.start := (V.C.lattice _).mp V.D.lattice.one_mem

theorem degree : ∃ k, ∀ i, Vanish k (V.coord i) := by
  choose b hb using fun i => (show ∃ k, Vanish k (V.coord i) from V.poly i)
  exact ⟨Finset.univ.sup b,fun i =>
    vanish_mono (hb i) (Finset.le_sup (Finset.mem_univ i))⟩

abbrev Data (n k : ℕ) := (Fin n → ℤ) × (((Fin 3 × Fin n) → Fin (k+1)) → Fin n → ℤ)

def Fits {k : ℕ} (s : Data n k) : Prop :=
  (∀ i, Vanish k (V.coord i)) ∧ (∀ i, V.start i = s.1 i) ∧
  ∀ v i, V.rule (gridPoint v) i = s.2 v i

theorem table : ∃ (k : ℕ) (s : Data n k), V.Fits s := by
  obtain ⟨k,hk⟩ := V.degree
  choose c hc using V.start_grid
  have h (v : (Fin 3 × Fin n) → Fin (k+1)) : Grid (V.rule (gridPoint v)) :=
    V.on_grid fun i => ⟨(v i).val,by simp [gridPoint]⟩
  choose y hy using fun v i => h v i
  exact ⟨k,(c,y),hk,hc,hy⟩

end View

end Katznelson.Flag
end
