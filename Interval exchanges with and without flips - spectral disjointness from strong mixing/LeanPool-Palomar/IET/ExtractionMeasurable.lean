module

public import IET.ExtractionPiece
public import Mathlib.LinearAlgebra.Trace

/-! # Measurable linear algebra over a field of rational functions

The coefficients are allowed to range in any class of scalar sections
closed under field operations with measurable zero tests. This avoids
putting a topology on the field. Coordinate-free formulations let us
apply the same constructions to spaces of matrices and spaces of maps.
-/

@[expose] public section
noncomputable section
namespace IET.Extraction

open Filter MeasureTheory Module

variable {X K A B C : Type*} [MeasurableSpace X] [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]

/-- Scalar sections with pointwise field operations (including 0⁻¹ = 0). -/
structure Regular (X K : Type*) [MeasurableSpace X] [Field K] where
  reg : (X → K) → Prop
  const : ∀ t, reg (fun _ => t)
  add : ∀ {u v}, reg u → reg v → reg (fun x => u x + v x)
  mul : ∀ {u v}, reg u → reg v → reg (fun x => u x * v x)
  inv : ∀ {u}, reg u → reg (fun x => (u x)⁻¹)
  test : ∀ {u}, reg u → MeasurableSet {x | u x = 0}
  glue : ∀ {u v}, reg u → reg v → ∀ s : Set X, MeasurableSet s →
    ∀ [DecidablePred (· ∈ s)], reg (fun x => if x ∈ s then u x else v x)

namespace Regular

variable {J : Regular X K} {u v : X → K} {a b : X → A}
  {f g : X → A →ₗ[K] B} {l : X → B →ₗ[K] C}

theorem sub (hu : J.reg u) (hv : J.reg v) : J.reg (fun x => u x - v x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using J.add hu (J.mul (J.const (-1)) hv)

theorem eq (hu : J.reg u) (hv : J.reg v) : MeasurableSet {x | u x = v x} := by
  simpa only [sub_eq_zero] using J.test (J.sub hu hv)

theorem sum {ι : Type*} (s : Finset ι) (t : ι → X → K) (ht : ∀ i, J.reg (t i)) :
    J.reg (fun x => ∑ i ∈ s, t i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using J.const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact J.add (ht i) ih

/-- Regularity in every fixed linear coordinate. -/
def Vec (J : Regular X K) (a : X → A) : Prop :=
  ∀ p : A →ₗ[K] K, J.reg (fun x => p (a x))

/-- A family of linear maps is regular on constant vectors. -/
def Hom (J : Regular X K) (f : X → A →ₗ[K] B) : Prop :=
  ∀ v : A, J.Vec (fun x => f x v)

theorem constant (J : Regular X K) (z : A) : J.Vec (fun _ => z) :=
  fun p => J.const (p z)

theorem fixed (J : Regular X K) (L : A →ₗ[K] B) : J.Hom (fun _ => L) :=
  fun w => J.constant (L w)

theorem Vec.add (ha : J.Vec a) (hb : J.Vec b) : J.Vec (fun x => a x + b x) := by
  intro p
  simp only [map_add]
  exact J.add (ha p) (hb p)

theorem Vec.sub (ha : J.Vec a) (hb : J.Vec b) : J.Vec (fun x => a x - b x) := by
  intro p
  simp only [map_sub]
  exact J.sub (ha p) (hb p)

theorem Vec.smul (ha : J.Vec a) (hu : J.reg u) : J.Vec (fun x => u x • a x) := by
  intro p
  simp only [map_smul, smul_eq_mul]
  exact J.mul hu (ha p)

theorem Vec.map (ha : J.Vec a) (L : A →ₗ[K] B) : J.Vec (fun x => L (a x)) :=
  fun p => ha (p.comp L)

theorem Vec.sum {ι : Type*} (s : Finset ι) (t : ι → X → A) (ht : ∀ i, J.Vec (t i)) :
    J.Vec (fun x => ∑ i ∈ s, t i x) := by
  intro p
  simp only [map_sum]
  exact J.sum s (fun i x => p (t i x)) (fun i => ht i p)

theorem Vec.scalar (hu : J.Vec u) : J.reg u := hu LinearMap.id

theorem of_scalar (hu : J.reg u) : J.Vec u := by
  simpa only [smul_eq_mul, mul_one] using (J.constant (1 : K)).smul hu

theorem of_vec (hf : J.Vec f) : J.Hom f := fun w =>
  hf.map (LinearMap.applyₗ (R := K) (M₂ := B) w)

theorem Hom.vec [FiniteDimensional K A] (hf : J.Hom f) : J.Vec f := by
  let e := finBasis K A
  let F (i) (v : B) := (e.coord i).smulRight v
  let L (i) : B →ₗ[K] (A →ₗ[K] B) :=
    { toFun := F i
      map_add' := by intros; ext; simp [F,smul_add]
      map_smul' := by
        intro r b
        ext w
        change e.coord i w • (r • b) = r • (e.coord i w • b)
        exact smul_comm _ _ _ }
  have he : (fun x => ∑ i, L i (f x (e i))) = f := by
    funext x
    ext a
    simp only [LinearMap.sum_apply, L, F, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smulRight_apply, Basis.coord_apply]
    simpa only [map_sum,map_smul] using congrArg (f x) (e.sum_repr a)
  rw [← he]
  exact Vec.sum Finset.univ (fun i x => L i (f x (e i))) (fun i => (hf (e i)).map (L i))

theorem Hom.apply [FiniteDimensional K A] (hf : J.Hom f) (ha : J.Vec a) :
    J.Vec (fun x => f x (a x)) := by
  let e := finBasis K A
  have he : (fun x => ∑ i, e.coord i (a x) • f x (e i)) = (fun x => f x (a x)) := by
    funext x
    simpa only [map_sum,map_smul,Basis.coord_apply] using congrArg (f x) (e.sum_repr (a x))
  rw [← he]
  exact Vec.sum Finset.univ (fun i x => e.coord i (a x) • f x (e i))
    (fun i => (hf (e i)).smul (ha (e.coord i)))

theorem Hom.comp [FiniteDimensional K B] (hl : J.Hom l) (hf : J.Hom f) :
    J.Hom (fun x => (l x).comp (f x)) := fun w => hl.apply (hf w)

theorem Hom.sub (hf : J.Hom f) (hg : J.Hom g) : J.Hom (fun x => f x - g x) :=
  fun w => (hf w).sub (hg w)

theorem Hom.add (hf : J.Hom f) (hg : J.Hom g) : J.Hom (fun x => f x + g x) :=
  fun w => (hf w).add (hg w)

end Regular
end IET.Extraction
end
