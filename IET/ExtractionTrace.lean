module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Artinian.Module

/-! # The common-kernel test for a trace radical

A multiplicatively closed subspace of traceless endomorphisms cannot
contain a map fixing a nonzero vector. We use a minimal image and produce
an idempotent in the subspace; Newton's identities are unnecessary.
-/

@[expose] public section
noncomputable section

open Module LinearMap

namespace IET.Extraction

variable {K E : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E]

/-- A subspace of traceless endomorphisms closed under composition acts
without nonzero fixed vectors. -/
theorem trace_zero_no_fixed (I : Submodule K (E →ₗ[K] E))
    (hI : ∀ f ∈ I, ∀ g ∈ I, f.comp g ∈ I)
    (htr : ∀ f ∈ I, trace K E f = 0)
    {x : E} {f : E →ₗ[K] E} (hf : f ∈ I) (hfx : f x = x) : x = 0 := by
  obtain ⟨b, ⟨hb, hbx⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun g : E →ₗ[K] E => g ∈ I ∧ g x = x) LinearMap.range ⟨f, hf, hfx⟩
  have hle : range (b.comp b) ≤ range b := by
    rintro _ ⟨v, rfl⟩
    exact ⟨b v, rfl⟩
  have hrev : range b ≤ range (b.comp b) :=
    hmin ⟨hI _ hb _ hb, by rw [comp_apply, hbx, hbx]⟩ hle
  let B : range b →ₗ[K] range b := b.restrict (fun v _ => ⟨v, rfl⟩)
  have hsurj : Function.Surjective B := by
    intro y
    obtain ⟨v, hv⟩ := hrev y.property
    exact ⟨⟨b v, v, rfl⟩, Subtype.ext hv⟩
  have hinj : Set.InjOn b (range b) := by
    intro v hv w hw he
    have hs := LinearMap.injective_iff_surjective.mpr hsurj
    have hw' : (⟨v, hv⟩ : range b) = ⟨w, hw⟩ := hs (Subtype.ext he)
    exact congrArg Subtype.val hw'
  let W : Submodule K (E →ₗ[K] E) :=
    { carrier := {g | g ∈ I ∧ ∀ v, g v ∈ range b}
      add_mem' := fun ha hc => ⟨I.add_mem ha.1 hc.1,
        fun v => (range b).add_mem (ha.2 v) (hc.2 v)⟩
      zero_mem' := ⟨I.zero_mem, fun _ => (range b).zero_mem⟩
      smul_mem' := fun c _ ha => ⟨I.smul_mem c ha.1, fun v => (range b).smul_mem c (ha.2 v)⟩ }
  let H : W →ₗ[K] W :=
    { toFun := fun g => ⟨b.comp g.val, hI _ hb _ g.property.1, fun v => ⟨g.val v, rfl⟩⟩
      map_add' := fun g k => Subtype.ext (by ext v; simp)
      map_smul' := fun c g => Subtype.ext (by ext v; simp) }
  have hHi : Function.Injective H := by
    intro g k he
    apply Subtype.ext
    exact LinearMap.ext fun v => hinj (g.property.2 v) (k.property.2 v)
      (congrArg (fun z : W => z.val v) he)
  obtain ⟨e, he⟩ := (LinearMap.injective_iff_surjective.mp hHi)
    ⟨b, hb, fun v => ⟨v, rfl⟩⟩
  have hbe (v : E) : b (e.val v) = b v := congrArg (fun z : W => z.val v) he
  have hid : IsIdempotentElem e.val := by
    exact LinearMap.ext fun v => hinj (e.property.2 (e.val v)) (e.property.2 v) (hbe (e.val v))
  have hz := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hid (htr e.val e.property.1)
  have heq := hbe x
  rw [hz, LinearMap.zero_apply, map_zero, hbx] at heq
  exact heq.symm

/-- Every nonzero invariant subspace contains a nonzero vector killed by
the entire traceless algebra. In particular this applies to either block
in the direct sum representation. -/
theorem common_kernel (I : Submodule K (E →ₗ[K] E))
    (hI : ∀ f ∈ I, ∀ g ∈ I, f.comp g ∈ I)
    (htr : ∀ f ∈ I, trace K E f = 0)
    (P : Submodule K E) (hne : P ≠ ⊥) (hP : ∀ f ∈ I, ∀ x ∈ P, f x ∈ P) :
    ∃ x ∈ P, x ≠ 0 ∧ ∀ f ∈ I, f x = 0 := by
  let ev (x : E) : I →ₗ[K] E :=
    { toFun := fun f => f.val x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨x, ⟨hx, hx0⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun x => x ∈ P ∧ x ≠ 0) (fun x => range (ev x)) (Submodule.exists_mem_ne_zero_of_ne_bot hne)
  refine ⟨x, hx, hx0, fun f hf => ?_⟩
  by_contra hfx
  have hle : range (ev (f x)) ≤ range (ev x) := by
    rintro _ ⟨g, rfl⟩
    exact ⟨⟨g.val.comp f, hI _ g.property f hf⟩, rfl⟩
  have hrev : range (ev x) ≤ range (ev (f x)) := hmin ⟨hP _ hf _ hx, hfx⟩ hle
  obtain ⟨g, hg⟩ := hrev (show f x ∈ range (ev x) from ⟨⟨f, hf⟩, rfl⟩)
  exact hfx (trace_zero_no_fixed I hI htr g.property hg)

/-- Trace-pairing radical in a concrete unital operator algebra. -/
def traceRadical (A : Subalgebra K (Module.End K E)) : Submodule K (E →ₗ[K] E) where
  carrier := {f | f ∈ A ∧ ∀ g ∈ A, trace K E (f.comp g) = 0}
  zero_mem' := ⟨A.zero_mem, fun g _ => by simp⟩
  add_mem' := fun hf hg => ⟨A.add_mem hf.1 hg.1, fun b hb => by
    rw [LinearMap.add_comp, map_add, hf.2 b hb, hg.2 b hb, add_zero]⟩
  smul_mem' := fun c _ hf => ⟨A.toSubmodule.smul_mem c hf.1, fun b hb => by
    rw [LinearMap.smul_comp, map_smul, hf.2 b hb, smul_zero]⟩

/-- The common-kernel conclusion of the first step of the flag-splitting
argument, tested on an arbitrary nonzero invariant block. -/
theorem traceRadical_common_kernel (A : Subalgebra K (Module.End K E))
    (P : Submodule K E) (hne : P ≠ ⊥) (hP : ∀ f ∈ A, ∀ x ∈ P, f x ∈ P) :
    ∃ x ∈ P, x ≠ 0 ∧ ∀ f ∈ traceRadical A, f x = 0 := by
  refine common_kernel (traceRadical A) ?_ ?_ P hne (fun f hf => hP f hf.1)
  · intro f hf g hg
    exact ⟨A.mul_mem hf.1 hg.1, fun b hb => hf.2 (g.comp b) (A.mul_mem hg.1 hb)⟩
  · intro f hf
    exact hf.2 1 A.one_mem

end IET.Extraction
end
