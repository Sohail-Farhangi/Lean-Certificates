module

public import IET.ClockLong

/-!
# Scalar change in endpoint coordinates

Work with representatives to avoid identifying different quotient types.
The equations defining every term of the filtration and its embeddings
are preserved under any compatible change of scalar field.
-/

@[expose] public section
noncomputable section

namespace IET.Slide

open IET.Endpoint IET.Vertex
open scoped Matrix

variable {ι F K : Type*} [Field F] [Field K] {u v : List ι}
  {q : ι → Fˣ} {p : ι → Kˣ} (σ : K ≃+* F)

/-- A label change means that the values of all letters agree after
pullback, not that a particular choice of lattice bases agrees. -/
def Compatible (p : ι → Kˣ) (q : ι → Fˣ) : Prop := ∀ i, σ (p i : K) = (q i : F)

def rebase (d : Data ι K) : Data ι F := ⟨σ ∘ d.L,σ ∘ d.R,σ ∘ d.l,σ ∘ d.r⟩

theorem rebase_path {a b : ι → K} {x y : K} (h : Path a b x u y) :
    Path (σ ∘ a) (σ ∘ b) (σ x) u (σ y) := by
  induction u generalizing x with
  | nil => exact congrArg σ (show x = y from h)
  | cons i u ih =>
    rw [Endpoint.Path] at h ⊢
    exact ⟨congrArg σ h.1,ih h.2⟩

theorem rebase_cycle (d : Data ι K) : cycle (rebase σ d) = σ ∘ cycle d := by
  ext
  simp [cycle,rebase]

theorem rebase_top (d : Data ι K) : topValue (rebase σ d) = σ ∘ topValue d := by
  funext x
  rcases x with ⟨i,b⟩
  cases b <;> rfl

variable {σ} (h : Compatible σ p q)

include h in
theorem Compatible.symm : Compatible σ.symm q p := by
  intro i
  rw [← h i,σ.symm_apply_apply]

include h in
theorem Compatible.cochain (d : Data ι K) :
    Endpoint.cochain q (rebase σ d) = σ ∘ Endpoint.cochain p d := by
  ext i
  simp [Endpoint.cochain,rebase,h i]

include h in
theorem Compatible.valid {d : Data ι K} (hd : Valid u v p d) : Valid u v q (rebase σ d) := by
  obtain ⟨hf,c,e,a,b⟩ := hd
  refine ⟨?_,σ c,σ e,rebase_path σ a,rebase_path σ b⟩
  intro i
  simpa [rebase,h i] using congrArg σ (hf i)

include h in
theorem Compatible.homogeneous {d : Data ι K} (hd : Homogeneous u v p d) :
    Homogeneous u v q (rebase σ d) := by
  have hv := h.valid (valid_of_homogeneous hd)
  refine ⟨hv.1,hv.2,?_⟩
  rw [h.cochain,hd.2.2]
  ext
  simp

variable [Fintype ι]

include h in
theorem Compatible.moment (y : ι → K) :
    Slide.moment q (σ ∘ y) = σ (Slide.moment p y) := by
  change cob q⁻¹ ⬝ᵥ (σ ∘ y) = σ (cob p⁻¹ ⬝ᵥ y)
  simp [dotProduct,cob,← h _]

include h in
theorem Compatible.cycles (y : ι → K) : σ ∘ y ∈ Cycles q ↔ y ∈ Cycles p := by
  rw [← moment_ker,← moment_ker,LinearMap.mem_ker,LinearMap.mem_ker,h.moment,
    map_eq_zero_iff _ σ.injective]

def Compatible.cycleMap (y : Cycles p) : Cycles q := ⟨σ ∘ y.val,(h.cycles _).mpr y.property⟩

variable (hu : OrderList u) (hv : OrderList v)

theorem Compatible.ker (y : Cycles p) :
    h.cycleMap y ∈ (period hu hv q).ker ↔ y ∈ (period hu hv p).ker := by
  rw [kernel_iff,kernel_iff]
  constructor
  · rintro ⟨d,c,e,hf,hp,hc,h0⟩
    obtain ⟨hf',⟨c',e',hp'⟩,h0'⟩ := h.symm.homogeneous
      (show Homogeneous u v q d from ⟨hf,⟨c,e,hp⟩,h0⟩)
    refine ⟨_,_,_,hf',hp',?_,h0'⟩
    rw [rebase_cycle,hc]
    ext
    simp [cycleMap]
  · rintro ⟨d,c,e,hf,hp,hc,h0⟩
    obtain ⟨hf',⟨c',e',hp'⟩,h0'⟩ := h.homogeneous
      (show Homogeneous u v p d from ⟨hf,⟨c,e,hp⟩,h0⟩)
    refine ⟨_,_,_,hf',hp',?_,h0'⟩
    rw [rebase_cycle,hc]
    rfl

def Compatible.onKernel (y : (period hu hv p).ker) : (period hu hv q).ker :=
  ⟨h.cycleMap y.val,(h.ker hu hv _).mpr y.property⟩

theorem Compatible.coord (hp : ∃ i, p i ≠ 1) (hq : ∃ i, q i ≠ 1)
    (y : (period hu hv p).ker) :
    coordinates hu hv hq (h.onKernel hu hv y) = σ ∘ coordinates hu hv hp y := by
  obtain ⟨hd,hc⟩ := vertices_spec hu hv y
  obtain ⟨hd',hc'⟩ := vertices_spec hu hv (h.onKernel hu hv y)
  have he := homogeneous_unique hu hv hq (h.homogeneous hd) hd'
    (hc'.trans (by rw [rebase_cycle,hc]; rfl))
  exact (congrArg topValue he).trans (rebase_top _ _)

theorem Compatible.period_mk (y : Cycles p) :
    ∃ x, period hu hv p y = (line p).mkQ x ∧
      period hu hv q (h.cycleMap y) = (line q).mkQ (σ ∘ x) := by
  obtain ⟨hd,hp,hc⟩ := rep_spec hu hv y
  obtain ⟨hd',c,e,hp'⟩ := h.valid (show Valid u v p (rep hu hv y) from ⟨hd,_,_,hp⟩)
  refine ⟨_,period_eq hu hv y hd hp hc,?_⟩
  have he : cycle (rebase σ (rep hu hv y)) = (h.cycleMap y).val := by
    rw [rebase_cycle,hc]
    rfl
  rw [period_eq hu hv _ hd' hp' he,h.cochain]

end IET.Slide

end
