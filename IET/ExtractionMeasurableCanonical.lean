module

public import IET.ExtractionMeasurableSupport

/-! # Canonical projections commute with additive coordinate actions -/

@[expose] public section
noncomputable section
namespace IET.Extraction.Regular

open Filter MeasureTheory Module

variable {X K ι : Type*} [MeasurableSpace X] [Field K] [Fintype ι]
    {U V : Submodule K (ι → K)} {J : Regular X K}

/-- Fixed once and for all by the zero pattern of the coordinate minors. -/
def canonical (U : Submodule K (ι → K)) := (coords K (supportSet U)).projection U (coord_compl U)

theorem canonical_sub (U : Submodule K (ι → K)) (v : ι → K) : canonical U v - v ∈ U :=
  by simpa only [neg_sub,canonical] using U.neg_mem (Submodule.sub_projection_mem (coord_compl U) v)

theorem canonical_zero {v : ι → K} (h : v ∈ U) : canonical U v = 0 :=
  (Submodule.projection_apply_eq_zero_iff (coord_compl U)).mpr h

theorem canonical_unique {v w : ι → K} (hw : w ∈ coords K (supportSet U))
    (hv : w - v ∈ U) : canonical U v = w := by
  have he : canonical U (w - v) = 0 := canonical_zero hv
  rw [map_sub,sub_eq_zero] at he
  exact he.symm.trans (Submodule.projection_apply_of_mem_left (coord_compl U) hw)

theorem canonical_commutes (f : K →+ K) (h : ∀ v ∈ U, f ∘ v ∈ V)
    (he : supportSet U = supportSet V) (v : ι → K) :
    canonical V (f ∘ v) = f ∘ canonical U v := by
  apply canonical_unique
  · rw [← he]
    intro i hi
    have hz : canonical U v i = 0 := Submodule.projection_apply_mem (coord_compl U) v i hi
    rw [Function.comp_apply,hz,map_zero]
  · have hs : f ∘ canonical U v - f ∘ v = f ∘ (canonical U v - v) :=
      funext fun _ => (map_sub f _ _).symm
    rw [hs]
    exact h _ (canonical_sub U v)

theorem canonical_additive (f : K →+ K) (h : ∀ v ∈ U, f ∘ v ∈ U) (v : ι → K) :
    canonical U (f ∘ v) = f ∘ canonical U v := canonical_commutes f h rfl v

theorem canonical_natural (σ : K ≃+* K) (h : ∀ v, σ ∘ v ∈ V ↔ v ∈ U) (v : ι → K) :
    canonical V (σ ∘ v) = σ ∘ canonical U v := by
  apply canonical_commutes σ.toAddMonoidHom (fun a => (h a).mpr) _ v
  unfold supportSet
  congr 1
  ext s
  change Disjoint U (coords K s) ↔ Disjoint V (coords K s)
  rw [Submodule.disjoint_def,Submodule.disjoint_def]
  constructor
  · intro hu w hw hs
    have hm : σ ∘ (σ.symm ∘ w) = w := funext (fun _ => σ.apply_symm_apply _)
    have hz := hu (σ.symm ∘ w) ((h _).mp (by rw [hm]; exact hw)) (show σ.symm ∘ w ∈ coords K s from
      fun i hi => by rw [Function.comp_apply, hs i hi,map_zero])
    rw [← hm,hz]
    exact funext fun _ => map_zero σ
  · intro hv w hw hs
    have hz := hv (σ ∘ w) ((h _).mpr hw) (show σ ∘ w ∈ coords K s from
      fun i hi => by rw [Function.comp_apply,hs i hi,map_zero])
    exact funext fun i => σ.injective ((congrFun hz i).trans (map_zero _).symm)

end IET.Extraction.Regular
end
