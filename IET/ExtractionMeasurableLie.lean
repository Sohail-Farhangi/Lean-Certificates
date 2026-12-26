module

public import IET.ExtractionMeasurableAdjoin
public import IET.SplitBlock

/-! # Measurability of infinitesimal stabilizers and common kernels -/

@[expose] public section
noncomputable section
namespace IET.Split

open Filter MeasureTheory Module IET.Extraction

variable {X K A B M : Type*} [MeasurableSpace X] [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup M] [Module K M]
    {μ : Measure X} {S : X → X} {J : Regular X K}
    {s : X → K ≃+* K} {σ : K ≃+* K}

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

def actionPair : (End K A × End K B) →ₗ[K] End K (B →ₗ[K] A) where
  toFun t := {
    toFun v := t.1.comp v - v.comp t.2
    map_add' := by intros; rw [LinearMap.comp_add,LinearMap.add_comp,add_sub_add_comm]
    map_smul' := by intros; rw [LinearMap.comp_smul,LinearMap.smul_comp,← smul_sub]; rfl }
  map_add' := by intros; ext v b; simp [add_sub_add_comm]
  map_smul' := by intros; ext v b; simp [smul_sub]

def pairMap : (End K A × End K B) →ₗ[K] End K (A × B) where
  toFun t := t.1.prodMap t.2
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

variable [FiniteDimensional K A] [FiniteDimensional K B]
  {W : X → Submodule K (B →ₗ[K] A)} {p : X → B →ₗ[K] A}

theorem block_good (hw : J.Good W) (hp : J.Hom p) :
    J.Good (fun x => (Block (W x) (p x)).toSubmodule) := by
  let F (x) : End K (B →ₗ[K] A) →ₗ[K] (B →ₗ[K] A) := LinearMap.applyₗ (p x)
  have hf : J.Hom F := fun a => hp.vec.map a
  have hg := (((hw.blocks hw).inf (hw.comap hf)).comap (J.fixed actionPair)).map (J.fixed pairMap)
  let V := fun x => (((block (W x) (W x)) ⊓ (W x).comap (F x)).comap actionPair).map pairMap
  have he (x : X) : V x = (Block (W x) (p x)).toSubmodule := by
    ext f
    constructor
    · rintro ⟨⟨a,b⟩,⟨h,h'⟩,rfl⟩
      exact ⟨a,b,rfl,h,h'⟩
    · rintro ⟨a,b,rfl,h,h'⟩
      exact ⟨(a,b),⟨h,h'⟩,rfl⟩
  exact (funext he) ▸ (show J.Good V from hg)

def tracePair [FiniteDimensional K M] : End K M →ₗ[K] End K M →ₗ[K] K :=
  (LinearMap.llcomp K (End K M) (End K M) K (LinearMap.trace K M)).comp
    (LinearMap.mul K (End K M))

theorem radical_good [FiniteDimensional K M] {R : X → Subalgebra K (End K M)}
    (hr : J.Good (fun x => (R x).toSubmodule)) :
    J.Good (fun x => traceRadical (R x)) :=
  by
    have he (x : X) : traceRadical (R x) =
        (R x).toSubmodule ⊓ (block (R x).toSubmodule ⊥).comap (tracePair (M := M)) := by
      ext f
      exact Iff.rfl
    simp only [he]
    exact hr.inf (hr.all (tracePair (M := M)) J.bot)

/-- Common null space on a prescribed coordinate axis. -/
def killed (e : A →ₗ[K] M) (U : Submodule K (End K M)) : Submodule K A :=
  (block U ⊥).comap ((LinearMap.applyₗ (R := K) (M₂ := M)).comp e)

theorem killed_good [FiniteDimensional K M] (e : A →ₗ[K] M) {U : X → Submodule K (End K M)}
    (hu : J.Good U) : J.Good (fun x => killed e (U x)) :=
  hu.all _ J.bot

end IET.Split
end
