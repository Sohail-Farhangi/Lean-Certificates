module

public import IET.ExtractionMeasurableRule
public import IET.SplitTrace

/-! # Closure of regular subspaces under finite sums and bilinear spans -/

@[expose] public section
noncomputable section
namespace IET.Extraction

open Filter MeasureTheory Module IET.Flags

variable {X K A B M : Type*} [MeasurableSpace X] [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup M] [Module K M]
    {μ : Measure X} {S : X → X} {J : Regular X K}
    {s : X → K ≃+* K} {σ : K ≃+* K}

namespace Regular

variable {U V : X → Submodule K A} {W : X → Submodule K B}

theorem constant_good (J : Regular X K) [FiniteDimensional K A] (S : Submodule K A) :
    J.Good (fun _ => S) := by
  simpa only [Submodule.ker_mkQ] using (J.fixed S.mkQ).ker

variable [FiniteDimensional K A] [FiniteDimensional K B] [FiniteDimensional K M]

theorem Good.sup (hu : J.Good U) (hv : J.Good V) : J.Good (fun x => U x ⊔ V x) := by
  obtain ⟨p,hp,h⟩ := hu
  obtain ⟨q,hq,h'⟩ := hv
  let f (x) := (p x).coprod (q x)
  have hf : J.Hom f := fun v => (hp v.1).add (hq v.2)
  have he (x) : LinearMap.range (f x) = U x ⊔ V x := by
    rw [← (h x).range,← (h' x).range]
    exact LinearMap.range_coprod _ _
  simpa only [he] using hf.range

/-- Universal testing on a regular family reduces to a fixed linear map
into a regular Hom block. -/
theorem Good.all (b : A →ₗ[K] (B →ₗ[K] M)) (hw : J.Good W)
    {T : X → Submodule K M} (ht : J.Good T) :
    J.Good (fun x => (block (W x) (T x)).comap b) :=
  (hw.blocks ht).comap (J.fixed b)

def product (b : A →ₗ[K] (B →ₗ[K] M)) (U : Submodule K A) (V : Submodule K B) :=
  Submodule.span K {w | ∃ u ∈ U, ∃ v ∈ V, b u v = w}

theorem Good.product (b : A →ₗ[K] (B →ₗ[K] M)) (hu : J.Good U) (hw : J.Good W) :
    J.Good (fun x => Regular.product b (U x) (W x)) := by
  obtain ⟨p,hp,h⟩ := hu
  obtain ⟨q,hq,h'⟩ := hw
  let e := finBasis K A
  let d := finBasis K B
  let z (i : Fin (finrank K A) × Fin (finrank K B)) (x : X) :=
    b (p x (e i.1)) (q x (d i.2))
  have hz (i) : J.Vec (z i) := (of_vec ((hp _).map b)).apply (hq _)
  have hr := (columns z hz).range
  have he (x : X) : Regular.product b (U x) (W x) =
      Submodule.span K (Set.range (fun i => z i x)) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨u,hu,v,hv,rfl⟩
      rw [← (h x).map_id _ hu,← (h' x).map_id _ hv,← e.sum_repr u,← d.sum_repr v]
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
      apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem
      apply Submodule.sum_mem
      intro j _
      apply Submodule.smul_mem
      exact Submodule.subset_span ⟨(j,i),rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨_,(h x).map_mem _,_,(h' x).map_mem _,rfl⟩
  simpa only [Fintype.range_linearCombination,← he] using hr

end Regular
end IET.Extraction
end
