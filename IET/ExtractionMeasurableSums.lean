module

public import IET.ExtractionMeasurableDenominator
public import IET.ExtractionMeasurableProduct

/-! # Countable spans and restriction of regular spaces of relations -/

@[expose] public section
noncomputable section
namespace IET.Extraction.Regular

open Filter MeasureTheory Module

variable {X K E : Type*} [MeasurableSpace X] [Field K] [Field E] [Algebra K E]
    {J : Regular X K} {u v : X → E}

variable {A ι m : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K A]

theorem Glues.iSup [Countable ι] (h : J.Glues) (W : ι → X → Submodule K A)
    (hw : ∀ i, J.Good (W i)) : J.Good (fun x => ⨆ i, W i x) := by
  classical
  let V (s : Finset ι) (x : X) := s.sup (fun i => W i x)
  have hv (s) : J.Good (V s) := by
    induction s using Finset.induction_on with
    | empty => simpa only [V,Finset.sup_empty] using J.bot (A := A)
    | @insert i s _ ih =>
      simp only [show V (insert i s) = (fun x => W i x ⊔ V s x) from
        funext (fun _ => Finset.sup_insert)]
      exact (hw i).sup ih
  apply h.local_good
  apply local_of_cover V (fun s => ⋂ i, {x | W i x ≤ V s x}) hv
    (fun s => MeasurableSet.iInter (fun i => (hw i).le (hv s)))
  · intro x
    let U := ⨆ i, W i x
    have hc : IsCompactElement U := (Submodule.fg_iff_compact _).mp
      (Module.Finite.iff_fg.mp inferInstance)
    obtain ⟨s,hs⟩ := hc.exists_finset_of_le_iSup (fun i => W i x) (le_refl _)
    rw [← Finset.sup_eq_iSup] at hs
    exact ⟨s,Set.mem_iInter.mpr (fun i => (le_iSup (fun j => W j x) i).trans hs)⟩
  · intro s x hx
    exact le_antisymm (iSup_le (fun i => Set.mem_iInter.mp hx i))
      (Finset.sup_le (fun i _ => le_iSup (fun j => W j x) i))

theorem good_iInf [Fintype ι] (W : ι → X → Submodule K A)
    (hw : ∀ i, J.Good (W i)) : J.Good (fun x => ⨅ i, W i x) := by
  classical
  have hh (s : Finset ι) : J.Good (fun x => s.inf (fun i => W i x)) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.inf_empty] using J.top (A := A)
    | @insert i s _ ih =>
      simp only [Finset.inf_insert]
      exact (hw i).inf ih
  simpa only [Finset.inf_eq_iInf,Finset.mem_univ,iInf_true] using hh Finset.univ

theorem of_pi [Fintype m] {f : X → m → K} (h : ∀ i, J.reg (fun x => f x i)) :
    J.Vec f := by
  let b := Pi.basisFun K m
  have hv (i) := (J.constant (b i)).smul (h i)
  have he (x) : ∑ i, f x i • b i = f x := b.sum_repr _
  simpa only [he] using Vec.sum Finset.univ _ hv

/-- Test a fixed K-linear map for membership in regular E-subspaces. -/
theorem Glues.restrict [Fintype m] (h : J.Glues) {W : X → Submodule E (m → E)}
    (hw : (J.extension E).Good W) (L : A →ₗ[K] (m → E)) :
    J.Good (fun x => ((W x).restrictScalars K).comap L) := by
  obtain ⟨p,hp,hp'⟩ := hw
  let b := finBasis K A
  let z (i : m) (x : X) (j) := (p x (L (b j)) - L (b j)) i
  have hz (i) := h.dependences (f := z i) (fun j =>
    ((hp (L (b j))).sub ((J.extension E).constant (L (b j)))) (LinearMap.proj i))
  let T (i) (x) := (LinearMap.ker (Fintype.linearCombination K (z i x))).comap b.equivFun.toLinearMap
  have ht (i) : J.Good (T i) := (hz i).comap (J.fixed _)
  have he (x) : ((W x).restrictScalars K).comap L = ⨅ i, T i x := by
    ext v
    change L v ∈ W x ↔ _
    rw [(hp' x).mem_iff_map_id,
      ← sub_eq_zero,funext_iff,Submodule.mem_iInf]
    apply forall_congr'
    intro i
    rw [Submodule.mem_comap,LinearMap.mem_ker]
    let f : A →ₗ[K] E := (LinearMap.proj i).comp
      (((p x).restrictScalars K - LinearMap.id).comp L)
    have hh : Fintype.linearCombination K (z i x) (b.equivFun v) = f v := by
      rw [Fintype.linearCombination_apply]
      have aux := congrArg f (b.sum_repr v)
      simp only [map_sum,map_smul] at aux
      exact aux
    exact (show f v = 0 ↔ Fintype.linearCombination K (z i x) (b.equivFun v) = 0 by rw [hh])
  simp only [he]
  exact good_iInf T ht

end IET.Extraction.Regular
end
