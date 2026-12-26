module

public import IET.SplitAverage
public import IET.SplitCoordinates

/-! # Canonical matrix charts -/

@[expose] public section
noncomputable section
namespace IET.Split.Frames

open IET.Extraction IET.Extraction.Regular

variable {X ι κ E : Type*} [Field E] [MeasurableSpace X]

def flat : Matrix ι κ E ≃ₗ[E] (ι × κ → E) where
  toFun M i := M i.1 i.2
  invFun v := Matrix.of fun i j => v (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem flat_mem (W : Submodule E (Matrix ι κ E)) (v : ι × κ → E) :
    v ∈ W.map flat.toLinearMap ↔ flat.symm v ∈ W := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact hu
  · intro h
    exact ⟨_,h,rfl⟩

variable [Fintype ι] [Fintype κ]

def normQ (W : Submodule E (Matrix ι κ E)) : Module.End E (Matrix ι κ E) :=
  flat.symm.toLinearMap.comp ((canonical (W.map flat.toLinearMap)).comp flat.toLinearMap)

theorem normQ_chart (W : Submodule E (Matrix ι κ E)) : Chart W (normQ W) := by
  constructor
  · intro z
    constructor
    · intro he
      have h := canonical_sub (W.map flat.toLinearMap) (flat z)
      rw [show canonical (W.map flat.toLinearMap) (flat z) = 0 from congrArg flat he,
        zero_sub,Submodule.neg_mem_iff,flat_mem] at h
      exact h
    · intro h
      exact congrArg flat.symm (canonical_zero ((flat_mem W (flat z)).mpr h))
  · intro f hf z
    have he : ∀ v ∈ W.map flat.toLinearMap, f ∘ v ∈ W.map flat.toLinearMap := by
      intro v hv
      exact (flat_mem W _).mpr (hf _ ((flat_mem W _).mp hv))
    exact congrArg flat.symm (canonical_additive f he (flat z))

theorem normQ_natural (W V : Submodule E (Matrix ι κ E)) (σ : E ≃+* E)
    (h : ∀ z, z.map σ ∈ V ↔ z ∈ W) (z : Matrix ι κ E) :
    normQ V (z.map σ) = (normQ W z).map σ := by
  have he : ∀ v, σ ∘ v ∈ V.map flat.toLinearMap ↔ v ∈ W.map flat.toLinearMap := by
    intro v
    rw [flat_mem,flat_mem]
    exact h _
  exact congrArg flat.symm (canonical_natural σ he (flat z))

theorem normQ_good {J : Regular X E} {W : X → Submodule E (Matrix ι κ E)}
    (h : J.Good W) : J.Hom (fun x => normQ (W x)) :=
  (J.fixed flat.symm.toLinearMap).comp
    ((h.map (J.fixed flat.toLinearMap)).canonical.comp (J.fixed flat.toLinearMap))

end IET.Split.Frames
end
