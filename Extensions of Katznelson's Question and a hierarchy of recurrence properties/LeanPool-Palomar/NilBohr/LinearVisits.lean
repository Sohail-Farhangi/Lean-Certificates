module

public import NilBohr.SyndeticReturns
public import NilBohr.ProLimits
public import Mathlib.Topology.Homeomorph.Lemmas

/-! # Linear characteristic factors and simultaneous visits

The hypothesis on a factor is a qualitative lifting property at a single
fiber. The proof gives the bounded-gap conclusion for a finite family
of translates. Distinct blocks of slopes allow a single use of lifting.
-/

@[expose] public section
namespace NilBohr
open Function Set TopologicalSpace

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The linear characteristic-factor input. It suffices to lift an intersection
over one open set downstairs, with no control on the size of the step. -/
def LinearLifting (T : X ≃ₜ X) (π : X → Y) : Prop :=
  ∀ (ι : Type) [Fintype ι] (p : ι → ℕ), Injective p →
    ∀ V : ι → Set X, (∀ i, IsOpen (V i)) →
      (∃ y, ∀ i, y ∈ interior (π '' V i)) →
        ∃ t : ℕ, ∃ x : X, ∀ i, T^[p i * t] x ∈ V i

theorem factor_preimage_iterate (T : X ≃ₜ X) (R : Y ≃ₜ Y) (π : X → Y)
    (he : Semiconj π T R) (U : Set X) (n : ℕ) :
    π '' ((T : X → X)^[n] ⁻¹' U) = (R : Y → Y)^[n] ⁻¹' (π '' U) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨T^[n] x,hx,he.iterate_right n x⟩
  · rintro ⟨x,hx,hxy⟩
    obtain ⟨z,rfl⟩ := T.surjective.iterate n x
    exact ⟨z,hx,R.injective.iterate n ((he.iterate_right n z).symm.trans hxy)⟩

theorem Syndetic.shift_right {B : Set ℕ} (h : Syndetic B) (q : ℕ) :
    Syndetic {n | ∃ d ∈ B, n = q+d} := by
  obtain ⟨b, hb⟩ := h
  refine ⟨q+b, fun a ha => ?_⟩
  obtain ⟨i, hi, hi'⟩ := hb a ha
  exact ⟨q+i, by omega, a+i, hi', by omega⟩

theorem syndetic_visits [CompactSpace X] (T : X ≃ₜ X) (hm : ForwardMinimal T)
    {ι : Type} [Fintype ι] (p : ι → ℕ) (V : ι → Set X) (ho : ∀ i, IsOpen (V i))
    (h : ∃ t : ℕ, ∃ x : X, ∀ i, T^[p i * t] x ∈ V i) :
    Syndetic {t | ∃ x : X, ∀ i, T^[p i * t] x ∈ V i} := by
  obtain ⟨t, x, hx⟩ := h
  let W := ⋂ i, (T : X → X)^[p i * t] ⁻¹' V i
  have hW : IsOpen W := isOpen_iInter_of_finite fun i =>
    (ho i).preimage (T.continuous.iterate _)
  have hw : W.Nonempty := ⟨x, mem_iInter.mpr hx⟩
  apply ((syndetic_multipleReturns T hm W hW hw (Finset.univ.sup p)).shift_right t).mono
  rintro _ ⟨d, ⟨_, y, hy⟩, rfl⟩
  refine ⟨y, fun i => ?_⟩
  rw [Nat.mul_add, iterate_add_apply]
  exact mem_iInter.mp (hy (p i) (Finset.le_sup (f := p) (Finset.mem_univ i))) i

theorem blocks_injective (F : Finset ℕ) (ℓ : ℕ) :
    Injective (fun i : ↥F × Fin (ℓ+1) => i.1.val*(ℓ+1)+i.2.val) := by
  rintro ⟨f,j⟩ ⟨g,k⟩ h
  dsimp at h
  have he : f.val = g.val := by
    rcases lt_trichotomy f.val g.val with hlt|he|hlt
    · have := Nat.mul_le_mul_right (ℓ+1) hlt
      rw [Nat.succ_mul] at this
      omega
    · exact he
    · have := Nat.mul_le_mul_right (ℓ+1) hlt
      rw [Nat.succ_mul] at this
      omega
  have hh : f = g := Subtype.ext he
  subst g
  exact Prod.ext rfl (Fin.ext (by simpa using h))

/-- All the prescribed factor differences occur simultaneously upstairs after
a common shift. The good shifts have bounded gaps. -/
theorem finite_shift_lift [CompactSpace X] [Nonempty Y]
    (T : X ≃ₜ X) (R : Y ≃ₜ Y) (π : X → Y) (he : Semiconj π T R)
    (hm : ForwardMinimal T) (hr : ForwardMinimal R) (hl : LinearLifting T π)
    (U : Set X) (ho : IsOpen U) (ℓ : ℕ) (F : Finset ℕ)
    (hf : (↑F : Set ℕ) ⊆ multipleReturns R (interior (π '' U)) ℓ) :
    Syndetic {t | ∀ f ∈ F, f+t ∈ multipleReturns T U ℓ} := by
  classical
  let y : Y := Classical.ofNonempty
  let W (f : ↥F) := ⋂ j : Fin (ℓ+1), (R : Y → Y)^[j.val*f.val] ⁻¹' interior (π '' U)
  have hw (f : ↥F) : (W f).Nonempty := by
    obtain ⟨_, z, hz⟩ := hf f.property
    exact ⟨z, mem_iInter.mpr fun j => hz j.val (by omega)⟩
  have how (f : ↥F) : IsOpen (W f) :=
    isOpen_iInter_of_finite fun _ => isOpen_interior.preimage (R.continuous.iterate _)
  choose k _ hk using fun f : ↥F => hr y (W f) (how f) (hw f)
  let p (i : ↥F × Fin (ℓ+1)) := i.1.val*(ℓ+1)+i.2.val
  let n (i : ↥F × Fin (ℓ+1)) := i.2.val*i.1.val + k i.1
  let V (i : ↥F × Fin (ℓ+1)) := (T : X → X)^[n i] ⁻¹' U
  have hov (i) : IsOpen (V i) := ho.preimage (T.continuous.iterate _)
  have hy (i : ↥F × Fin (ℓ+1)) : y ∈ interior (π '' V i) := by
    unfold V
    rw [factor_preimage_iterate T R π he]
    apply interior_maximal (preimage_mono interior_subset)
      (isOpen_interior.preimage (R.continuous.iterate (n i)))
    unfold n
    rw [mem_preimage, iterate_add_apply]
    exact mem_iInter.mp (hk i.1) i.2
  apply (syndetic_visits T hm p V hov (hl _ p (blocks_injective F ℓ) V hov ⟨y, hy⟩)).mono
  rintro t ⟨x,hx⟩ f hF
  let g : ↥F := ⟨f,hF⟩
  have hpos := (hf hF).1
  refine ⟨by omega, T^[k g + f*(ℓ+1)*t] x, ?_⟩
  intro j hj
  let i : ↥F × Fin (ℓ+1) := (g, ⟨j, by omega⟩)
  have hi : T^[n i] (T^[p i * t] x) ∈ U := hx i
  rw [← iterate_add_apply] at hi ⊢
  have heq : j*(f+t) + (k g + f*(ℓ+1)*t) = n i + p i*t := by
    change _ = j*f + k g + (f*(ℓ+1)+j)*t
    ring
  rwa [heq]

end NilBohr
