module

public import IET.ExtractionMeasurableRelations
public import IET.ExtractionMeasurableSums

/-! # Reconstructing the space of relations from countably many tests -/

@[expose] public section
noncomputable section
namespace IET.Extraction.Regular

open Filter MeasureTheory Module

variable {X K E : Type*} [MeasurableSpace X] [Field K] [Field E] [Algebra K E]
    {J : Regular X K} {u v : X → E}

variable {ι m : Type*} [Fintype m]

def testSpace (K : Type*) [Field K] [Algebra K E] (z : m → E)
    (Y : ι → E) (s : Finset (List ι)) :=
  Submodule.span E (((LinearMap.ker (Fintype.linearCombination K
    (augmented z Y s))).map (readCoeffs K Y s)) : Set (m → E))

theorem relations_eq (K : Type*) [Field K] [Algebra K E] (z : m → E) (Y : ι → E) :
    relations (IntermediateField.adjoin K (Set.range Y)) z =
      ⨆ s, testSpace K z Y s := by
  classical
  let L := IntermediateField.adjoin K (Set.range Y)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨hv,hz⟩
    let r (i : Option m) : E := i.elim (-Fintype.linearCombination E z v) v
    have hr : ∀ i, r i ∈ L := by
      rintro (_|i)
      · exact L.neg_mem hz
      · exact hv i
    obtain ⟨s,d,hd,hh⟩ := common_denominator K Y r hr
    choose g hg using (show ∀ i, ∃ w, monMap K Y s w = monMap K Y s d * r i from hh)
    let u (i : Option m × s) := g i.1 i.2
    have hu : readCoeffs K Y s u = monMap K Y s d • v := funext fun i => hg (some i)
    have he : u ∈ LinearMap.ker (Fintype.linearCombination K (augmented z Y s)) := by
      rw [LinearMap.mem_ker,augmented_sum,hu,map_smul]
      change monMap K Y s (g none) + _ = 0
      rw [hg]
      change monMap K Y s d * (-Fintype.linearCombination E z v) +
        monMap K Y s d * Fintype.linearCombination E z v = 0
      rw [mul_neg,neg_add_cancel]
    apply le_iSup (fun s => testSpace K z Y s) s
    have hm : monMap K Y s d • v ∈ testSpace K z Y s :=
      Submodule.subset_span ⟨u,he,hu⟩
    simpa only [inv_smul_smul₀ hd] using (testSpace K z Y s).smul_mem (monMap K Y s d)⁻¹ hm
  · refine iSup_le fun s => Submodule.span_le.mpr ?_
    rintro _ ⟨u,hu,rfl⟩
    apply Submodule.subset_span
    refine ⟨fun i => monMap_mem K Y s (fun t => u (some i,t)),?_⟩
    change Fintype.linearCombination K (augmented z Y s) u = 0 at hu
    rw [augmented_sum] at hu
    rw [eq_neg_of_add_eq_zero_right hu]
    exact L.neg_mem (monMap_mem K Y s _)

variable {n : Type*} [Fintype n]

theorem Good.extended_span {W : X → Submodule K (n → K)}
    (hw : J.Good W) (D : X → (n → K) →ₗ[K] (m → E))
    (hd : ∀ u : X → n → K, J.Vec u → (J.extension E).Vec (fun x => D x (u x))) :
    (J.extension E).Good (fun x => Submodule.span E ((W x).map (D x) : Set (m → E))) := by
  obtain ⟨p,hp,h'⟩ := hw
  let b := Pi.basisFun K n
  let z (i : n) (x : X) := D x (p x (b i))
  have hz (i) : (J.extension E).Vec (z i) := hd _ (hp (b i))
  have he (x : X) : Submodule.span E ((W x).map (D x) : Set (m → E)) =
      LinearMap.range (Fintype.linearCombination E (fun i => z i x)) := by
    rw [Fintype.range_linearCombination]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨v,hv,rfl⟩
      rw [← (h' x).map_id _ hv,← b.sum_repr v]
      simp only [map_sum,map_smul]
      apply Submodule.sum_mem
      intro i _
      have hs : b.repr v i • D x (p x (b i)) =
          algebraMap K E (b.repr v i) • z i x := by
        funext j
        exact Algebra.smul_def _ _
      rw [hs]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨_,(h' x).map_mem _,rfl⟩
  simp only [he]
  exact (columns z hz).range

end IET.Extraction.Regular
end
