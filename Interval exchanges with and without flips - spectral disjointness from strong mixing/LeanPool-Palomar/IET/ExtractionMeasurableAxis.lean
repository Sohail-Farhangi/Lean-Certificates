module

public import IET.ExtractionMeasurableRank

/-! # Descent to a semilinear quotient in fixed measurable coordinates -/

@[expose] public section
noncomputable section
namespace IET.Extraction

open Filter MeasureTheory Module IET.Flags

variable {X K A B M : Type*} [MeasurableSpace X] [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup M] [Module K M]
    {μ : Measure X} {S : X → X} {J : Regular X K}
    {s : X → K ≃+* K} {σ : K ≃+* K}

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

omit [AddCommGroup A] in
theorem mem_image {a : A → A} (hi : Function.Injective a)
    {U : Set A} (v : A) : a v ∈ a '' U ↔ v ∈ U := by
  exact ⟨by rintro ⟨u,hu,he⟩; exact hi he ▸ hu, fun hv => ⟨v,hv,rfl⟩⟩

theorem image_mem {a : A → A} (hi : Function.Injective a)
    {U V : Submodule K A} (h : a '' (U : Set A) = (V : Set A)) (v : A) :
    a v ∈ V ↔ v ∈ U := by
  change a v ∈ (V : Set A) ↔ _
  rw [← h, mem_image hi]
  rfl

/-- The induced map is independent of the chosen section on the source. -/
theorem descend {U V U' V' : Submodule K A} {L L' : B →ₗ[K] A} {D D' : A →ₗ[K] B}
    (h : Presentation U V L D) (h' : Presentation U' V' L' D')
    (α : A ≃ₛₗ[(σ : K →+* K)] A)
    (hu : α '' (U : Set A) = (U' : Set A)) (hv : α '' (V : Set A) = (V' : Set A)) :
    ∃ β : B ≃ₛₗ[(σ : K →+* K)] B, ∀ v ∈ V, D' (α v) = β (D v) := by
  let f : B →ₛₗ[(σ : K →+* K)] B := D'.comp (α.toLinearMap.comp L)
  have he (v) (h₀ : v ∈ V) : D' (α v) = f (D v) := by
    apply sub_eq_zero.mp
    change D' (α v) - D' (α (L (D v))) = 0
    rw [← map_sub, ← map_sub]
    have hm := (image_mem α.injective hu _).mpr (h.modulo v h₀)
    exact (h'.ker _ (h'.le hm)).mpr hm
  have hi : Function.Injective f := by
    intro a b hab
    have hz : D' (α (L (a-b))) = 0 := (map_sub f _ _).trans (sub_eq_zero.mpr hab)
    have hm := (image_mem α.injective hv _).mpr (h.lift (a-b))
    have hu' := (image_mem α.injective hu _).mp ((h'.ker _ hm).mp hz)
    have h₀ := (h.ker _ (h.lift _)).mpr hu'
    exact sub_eq_zero.mp ((h.sectionMap _).symm.trans h₀)
  have hs : Function.Surjective f := by
    intro b
    obtain ⟨v,hv',ha⟩ : L' b ∈ α '' (V : Set A) := hv.symm ▸ h'.lift b
    exact ⟨D v, by rw [← he v hv',ha,h'.sectionMap]⟩
  exact ⟨LinearEquiv.ofBijective f ⟨hi,hs⟩,he⟩

def entries (σ : K ≃+* K) (ι : Type*) : (ι → K) ≃ₛₗ[(σ : K →+* K)] (ι → K) where
  toFun v := σ ∘ v
  invFun v := σ.symm ∘ v
  left_inv _ := funext (fun _ => σ.symm_apply_apply _)
  right_inv _ := funext (fun _ => σ.apply_symm_apply _)
  map_add' v w := funext (fun i => map_add σ (v i) (w i))
  map_smul' t v := funext (fun i => map_mul σ t (v i))

/-- Quotient coordinates in fixed spaces for a moving flag. -/
structure Axis (μ : Measure X) (S : X → X) (J : Regular X K) (α : Motion s A)
    (U V : X → Submodule K A) (B : Type*) [AddCommGroup B] [Module K B] where
  L : X → B →ₗ[K] A
  D : X → A →ₗ[K] B
  β : Motion s B
  hL : J.Hom L
  hD : J.Hom D
  coord : ∀ᵐ x ∂μ, Presentation (U x) (V x) (L x) (D x)
  carries : ∀ᵐ x ∂μ, ∀ v ∈ V x, D (S x) (α x v) = β x (D x v)

variable {α : Motion s A} {U V : X → Submodule K A}

theorem axis [FiniteDimensional K A] (hS : MeasurePreserving S μ μ)
    (hU : Stable μ S (act α) J.Good U) (hV : Stable μ S (act α) J.Good V) (hle : U ≤ᵐ[μ] V)
    (n : ℕ) (hr : ∀ᵐ x ∂μ, finrank K (V x) = finrank K (U x) + n) :
    Nonempty (Axis μ S J α U V (Fin n → K)) := by
  classical
  obtain ⟨L,D,hL,hD,h⟩ := hU.good.quotient hV.good hle n hr
  let P (x : X) (b : (Fin n → K) ≃ₛₗ[(s x : K →+* K)] (Fin n → K)) :=
    ∀ v ∈ V x, D (S x) (α x v) = b (D x v)
  let β : Motion s (Fin n → K) := fun x =>
    if hx : ∃ b, P x b then hx.choose else entries (s x) (Fin n)
  refine ⟨⟨L,D,β,hL,hD,h,?_⟩⟩
  filter_upwards [h,hS.quasiMeasurePreserving.ae h,hU.moves,hV.moves] with x hx hy hu hv
  have hex : ∃ b, P x b := descend hx hy (α x) hu hv
  change P x (β x)
  unfold β
  rw [dite_eq_left hex]
  exact hex.choose_spec

end IET.Extraction
end
