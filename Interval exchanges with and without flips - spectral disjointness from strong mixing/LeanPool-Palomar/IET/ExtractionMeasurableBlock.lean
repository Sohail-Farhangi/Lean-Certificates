module

public import IET.ExtractionMeasurableAxis

/-! # Hom spaces adapted to two filtrations -/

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

/-- Maps of the second space into the first taking U into V. This is a
linear condition even for moving U and V. -/
def block (U : Submodule K B) (V : Submodule K A) : Submodule K (B →ₗ[K] A) where
  carrier := {f | ∀ b ∈ U, f b ∈ V}
  add_mem' hf hg b hb := V.add_mem (hf b hb) (hg b hb)
  zero_mem' _ _ := V.zero_mem
  smul_mem' t _ hf b hb := V.smul_mem t (hf b hb)

def sandwich (D : A →ₗ[K] M) {N : Type*} [AddCommGroup N] [Module K N]
    (L : N →ₗ[K] B) : (B →ₗ[K] A) →ₗ[K] (N →ₗ[K] M) where
  toFun f := D.comp (f.comp L)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

theorem sandwich_reg [FiniteDimensional K A] {N : Type*}
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {D : X → A →ₗ[K] M} {L : X → N →ₗ[K] B} (hd : J.Hom D) (hl : J.Hom L) :
    J.Hom (fun x => sandwich (D x) (L x)) := by
  intro f
  have h : J.Hom (fun x => (D x).comp (f.comp (L x))) :=
    fun n => hd.apply ((hl n).map f)
  exact h.vec

theorem Regular.Good.blocks [FiniteDimensional K A] [FiniteDimensional K B]
    {U : X → Submodule K B} {V : X → Submodule K A}
    (hu : J.Good U) (hv : J.Good V) : J.Good (fun x => block (U x) (V x)) := by
  obtain ⟨p,hp,h⟩ := hu
  obtain ⟨q,hq,h'⟩ := hv
  have he : (fun x => block (U x) (V x)) =
      (fun x => LinearMap.ker (sandwich (q x - LinearMap.id) (p x))) := by
    funext x
    ext f
    constructor
    · intro h₀
      apply LinearMap.mem_ker.mpr
      ext b
      change q x (f (p x b)) - f (p x b) = 0
      exact sub_eq_zero.mpr ((h' x).map_id _ (h₀ _ ((h x).map_mem b)))
    · intro h₀ b hb
      have heq : q x (f (p x b)) - f (p x b) = 0 :=
        LinearMap.congr_fun (LinearMap.mem_ker.mp h₀) b
      rw [(h x).map_id _ hb] at heq
      exact (h' x).mem_iff_map_id.mpr (sub_eq_zero.mp heq)
  rw [he]
  exact (sandwich_reg (hq.sub (J.fixed LinearMap.id)) hp).ker

/-- Natural semilinear action on the space of homomorphisms. -/
def moved (α : A ≃ₛₗ[(σ : K →+* K)] A) (β : B ≃ₛₗ[(σ : K →+* K)] B)
    (f : B →ₗ[K] A) : B →ₗ[K] A where
  toFun b := α (f (β.symm b))
  map_add' := by intros; simp
  map_smul' := by
    intro r b
    rw [map_smulₛₗ,map_smul,map_smulₛₗ]
    change σ (σ.symm r) • _ = r • _
    rw [RingEquiv.apply_symm_apply]

def move (α : A ≃ₛₗ[(σ : K →+* K)] A) (β : B ≃ₛₗ[(σ : K →+* K)] B) :
    (B →ₗ[K] A) ≃ₛₗ[(σ : K →+* K)] (B →ₗ[K] A) where
  toFun := moved α β
  invFun := moved (σ := σ.symm) α.symm β.symm
  left_inv f := by
    ext b
    change α.symm (α (f (β.symm (β b)))) = f b
    rw [α.symm_apply_apply,β.symm_apply_apply]
  right_inv f := by
    ext b
    change α (α.symm (f (β (β.symm b)))) = f b
    rw [α.apply_symm_apply,β.apply_symm_apply]
  map_add' := by intros; ext; simp [moved]
  map_smul' := by intros; ext; exact α.map_smulₛₗ _ _

theorem move_apply (α : A ≃ₛₗ[(σ : K →+* K)] A) (β : B ≃ₛₗ[(σ : K →+* K)] B)
    (f : B →ₗ[K] A) (b : B) : move α β f (β b) = α (f b) := by
  change α (f (β.symm (β b))) = _
  rw [β.symm_apply_apply]

def motion (α : Motion s A) (β : Motion s B) : Motion s (B →ₗ[K] A) :=
  fun x => move (α x) (β x)

variable {α : Motion s A} {β : Motion s B}

theorem block_stable [FiniteDimensional K A] [FiniteDimensional K B]
    {U : X → Submodule K B} {V : X → Submodule K A}
    (hu : Stable μ S (act β) J.Good U) (hv : Stable μ S (act α) J.Good V) :
    Stable μ S (act (motion α β)) J.Good (fun x => block (U x) (V x)) := by
  refine ⟨hu.good.blocks hv.good,?_⟩
  filter_upwards [hu.moves,hv.moves] with x hx hy
  ext f
  obtain ⟨g,rfl⟩ := (move (α x) (β x)).surjective f
  change move (α x) (β x) g ∈ move (α x) (β x) '' (block (U x) (V x) : Set _) ↔ _
  rw [mem_image (move (α x) (β x)).injective]
  constructor
  · intro h b hb
    obtain ⟨v,hv',rfl⟩ : b ∈ β x '' (U x : Set B) := hx.symm ▸ hb
    rw [move_apply]
    exact (image_mem (α x).injective hy _).mpr (h _ hv')
  · intro h b hb
    have hm := h (β x b) ((image_mem (β x).injective hx _).mpr hb)
    rw [move_apply] at hm
    exact (image_mem (α x).injective hy _).mp hm

end IET.Extraction
end
