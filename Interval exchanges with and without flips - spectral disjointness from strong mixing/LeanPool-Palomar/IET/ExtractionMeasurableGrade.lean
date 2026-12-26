module

public import IET.ExtractionMeasurablePair

/-! # The restricted grade projection respects both transports -/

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

variable {N : Type*} [AddCommGroup N] [Module K N]
    {α : Motion s A} {β : Motion s B}
    {U V : X → Submodule K A} {W Z : X → Submodule K B}
    {H : X → Submodule K (B →ₗ[K] A)} {ℓ : X → (B →ₗ[K] A) →ₗ[K] K} {c : X → K}

def grade (P : Axis μ S J α U V M) (Q : Axis μ S J β W Z N) (x : X) :=
  sandwich (P.D x) (Q.L x)

omit [MeasurableSpace X] in
theorem graded {L : M →ₗ[K] A} {D : A →ₗ[K] M} {L' : N →ₗ[K] B} {D' : B →ₗ[K] N}
    {x : X} (ha : Presentation (U x) (V x) L D) (hb : Presentation (W x) (Z x) L' D')
    {f : B →ₗ[K] A} (hf : f ∈ window H U V W x)
    (v : B) (hv : v ∈ Z x) :
    D (f v) = sandwich D L' f (D' v) := by
  apply sub_eq_zero.mp
  change D (f v) - D (f (L' (D' v))) = 0
  rw [← map_sub,← map_sub]
  have hm := hf.2 _ (hb.modulo v hv)
  exact (ha.ker _ (ha.le hm)).mpr hm

theorem Line.grade_data (h : Line μ S J (motion α β) (window H U V W) ℓ c)
    (hmiss : ∀ᵐ x ∂μ, ∀ f ∈ window H U V W x, f ∈ block (Z x) (U x) → ℓ x f = 0)
    (hS : MeasurePreserving S μ μ) (hz : Stable μ S (act β) J.Good Z)
    (P : Axis μ S J α U V M) (Q : Axis μ S J β W Z N) :
    (∀ᵐ x ∂μ, Detects (window H U V W x) (ℓ x) (grade P Q x)) ∧
    (∀ᵐ x ∂μ, ∀ f ∈ window H U V W x, ∀ b, P.β x (grade P Q x f b) =
      grade P Q (S x) (motion α β x f) (Q.β x b)) := by
  constructor
  · filter_upwards [P.coord,Q.coord,h.nonzero,hmiss] with x ha hb hn hm
    refine ⟨hn,fun f hf h₀ => hm f hf ?_⟩
    intro b hZ
    apply (ha.ker _ (hf.1.2 b trivial)).mp
    rw [graded ha hb hf b hZ]
    exact LinearMap.congr_fun h₀ _
  · filter_upwards [P.carries,Q.carries,Q.coord,h.stable.moves,hz.moves,
      hS.quasiMeasurePreserving.ae P.coord,hS.quasiMeasurePreserving.ae Q.coord]
      with x ha hb hq hm hz hp' hq' f hf b
    have hf' : motion α β x f ∈ window H U V W (S x) :=
      (image_mem (motion α β x).injective hm f).mpr hf
    have hv := (image_mem (β x).injective hz _).mpr (hq.lift b)
    have he := graded hp' hq' hf' _ hv
    rw [hb _ (hq.lift b),hq.sectionMap] at he
    unfold grade
    rw [← he]
    change P.β x (P.D x (f (Q.L x b))) =
      P.D (S x) (move (α x) (β x) f (β x (Q.L x b)))
    rw [move_apply,ha _ (hf.1.2 _ trivial)]

end IET.Extraction
end
