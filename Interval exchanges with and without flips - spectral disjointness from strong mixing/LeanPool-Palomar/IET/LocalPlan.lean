module

public import IET.ClockScalarKernel
public import IET.ExtractionModuloLayer

/-! # Actual sections of the three layers of the inverse dual

The only choices made here are generalized linear inverses. They are
fixed once per countable combination of row orders and integer gains;
no compatibility is assumed between choices at different levels.
-/

@[expose] public section
noncomputable section
namespace IET.Extraction

open Filter MeasureTheory Module IET.Flags IET.Slide IET.Vertex IET.Coefficient
open scoped Matrix Classical

variable {X G K ι : Type*} [MeasurableSpace X] [Field K] [Fintype ι]
  [AddCommGroup G] [Algebra (Laurent G) K] [IsFractionRing (Laurent G) K]

local notation "φ" => algebraMap (Laurent G) K

namespace Reverse

variable {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]

theorem back_exists (f : A →ₗ[K] B) :
    ∃ t : B →ₗ[K] A, ∀ a, f (t (f a)) = f a := by
  obtain ⟨u,hu⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨v,hv⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
  refine ⟨u.comp v,fun a => ?_⟩
  have h : v (f a) = f.rangeRestrict a := LinearMap.congr_fun hv (f.rangeRestrict a)
  rw [LinearMap.comp_apply,h]
  exact congrArg Subtype.val (LinearMap.congr_fun hu (f.rangeRestrict a))

def back (f : A →ₗ[K] B) := (back_exists f).choose

theorem back_eq (f : A →ₗ[K] B) (a : A) : f (back f (f a)) = f a :=
  (back_exists f).choose_spec a

theorem back_inj (f : A →ₗ[K] B) (h : Function.Injective f) (a : A) : back f (f a) = a :=
  h (back_eq f a)

theorem back_surj (f : A →ₗ[K] B) (h : Function.Surjective f) (b : B) : f (back f b) = b := by
  obtain ⟨a,rfl⟩ := h b
  exact back_eq f a

@[ext] structure Tab (ι G : Type*) [AddCommGroup G] where
  u : List ι
  v : List ι
  g : ι → G
  hu : OrderList u
  hv : OrderList v
  hn : ∃ i, g i ≠ 0

namespace Tab

variable (K) (z : Tab ι G)

abbrev q := labels φ z.g
abbrev C := Cycles (z.q K)
abbrev π := period z.hu z.hv (z.q K)
def embed := (z.C K).subtype.comp (z.π K).ker.subtype
def Z := (z.embed K).range

omit [Fintype ι] in
theorem nontrivial : ∃ i, z.q K i ≠ 1 := by
  obtain ⟨i,hi⟩ := z.hn
  exact ⟨i,labels_nontrivial φ (IsFractionRing.injective _ _) z.g hi⟩

def coord := coordinates z.hu z.hv (z.nontrivial K)

def lowL : (ι → K) →ₗ[K] (ι × Bool → K) :=
  (z.coord K).comp (back (K := K) (A := (z.π K).ker) (B := ι → K) (z.embed K))
def lowR : (ι × Bool → K) →ₗ[K] (ι → K) :=
  (z.embed K).comp (back (K := K) (A := (z.π K).ker) (B := ι × Bool → K) (z.coord K))

theorem lowL_apply (y : (z.π K).ker) :
    z.lowL K (z.embed K y) = z.coord K y := by
  have he : Function.Injective (z.embed K) := fun _ _ h => Subtype.ext (Subtype.ext h)
  rw [lowL,LinearMap.comp_apply,back_inj _ he]

theorem lowR_apply (y : (z.π K).ker) :
    z.lowR K (z.coord K y) = z.embed K y := by
  have he : Function.Injective (z.coord K) := coordinates_injective z.hu z.hv (z.nontrivial K)
  rw [lowR,LinearMap.comp_apply,back_inj _ he]

omit [IsFractionRing (Laurent G) K]

theorem mem_Z (y : z.C K) : y.val ∈ z.Z K ↔ y ∈ (z.π K).ker := by
  constructor
  · rintro ⟨t,ht⟩
    exact (show t.val = y from Subtype.ext ht) ▸ t.property
  intro h
  exact ⟨⟨y,h⟩,rfl⟩

def midL := (back (line (z.q K)).mkQ).comp ((z.π K).comp (back (z.C K).subtype))
def midR := (z.C K).subtype.comp ((back (z.π K)).comp (line (z.q K)).mkQ)

theorem midL_apply (y : z.C K) :
    (line (z.q K)).mkQ (z.midL K y.val) = z.π K y := by
  unfold midL
  change (line (z.q K)).mkQ (back (line (z.q K)).mkQ
    (z.π K (back (z.C K).subtype ((z.C K).subtype y)))) = _
  rw [back_inj _ (z.C K).subtype_injective]
  exact back_surj _ (line (z.q K)).mkQ_surjective _

theorem midR_apply (y : z.C K) (b : ι → K) (h : (line (z.q K)).mkQ b = z.π K y) :
    z.midR K b - y.val ∈ z.Z K := by
  change (back (z.π K) ((line (z.q K)).mkQ b) - y : z.C K).val ∈ z.Z K
  rw [h,z.mem_Z K _,LinearMap.mem_ker,map_sub,back_eq,sub_self]

def topL : (ι → K) →ₗ[K] (Unit → K) := LinearMap.pi fun _ => moment (z.q K)
def topR : (Unit → K) →ₗ[K] (ι → K) := (back (moment (z.q K))).comp (LinearMap.proj ())

theorem topR_apply (y : ι → K) (b : Unit → K) (h : b () = moment (z.q K) y) :
    z.topR K b - y ∈ z.C K := by
  change back (moment (z.q K)) (b ()) - y ∈ Cycles (z.q K)
  rw [h,← moment_ker,LinearMap.mem_ker,map_sub,back_eq,sub_self]

end Tab
end Reverse
end IET.Extraction
end
