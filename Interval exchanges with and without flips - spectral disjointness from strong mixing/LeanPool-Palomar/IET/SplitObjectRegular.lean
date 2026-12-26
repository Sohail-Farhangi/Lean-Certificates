module

public import IET.SplitObject
public import IET.SplitEncodedRegular
public import IET.ExtractionMeasurableSubfield

/-! # Regularity of the homogeneous affine-point problem -/

@[expose] public section
noncomputable section
namespace IET.Split.Frames.Generic

open Matrix Module IET.Extraction IET.Extraction.Regular
variable {X ι κ K E : Type*} [Field K] [Field E] [Algebra K E] [MeasurableSpace X]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (G : Generic ι κ K E) {J : Regular X K}
  {W : X → Submodule K (Matrix ι κ K)} {p : X → Matrix ι κ K}

theorem twist_good (h : J.Vec p) : (J.extension E).Vec (fun x => G.twist (p x)) := by
  have hr : (J.extension E).Vec (fun x => flat (G.twist (p x))) := by
    apply of_pi
    intro i
    exact extension_apply (F := fun _ => G.observe i) (fun _ => (J.extension E).const _) h
  exact hr.map flat.symm.toLinearMap

theorem chart_good (h : J.Good W) :
    (J.extension E).Good (fun x => G.chart (W x)) := by
  obtain ⟨r,hr,hr'⟩ := h
  let e := finBasis K (Matrix ι κ K)
  let z (i) (x) := G.twist (r x (e i))
  have he (x) : G.chart (W x) = LinearMap.range
      (Fintype.linearCombination E (fun i => z i x)) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨v,hv,rfl⟩
      refine ⟨fun i => algebraMap K E (e.coord i v),?_⟩
      rw [Fintype.linearCombination_apply]
      ext i j
      have heq := congrArg ((G.observe (i,j)).comp (r x)) (e.sum_repr v)
      simp only [LinearMap.comp_apply,map_sum,map_smul,Algebra.smul_def,
        (hr' x).map_id v hv] at heq
      simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Basis.coord_apply]
      exact heq
    · rw [Fintype.range_linearCombination]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact G.mem_chart ((hr' x).map_mem _)
  simp only [he]
  exact (columns z (fun i => G.twist_good (hr (e i)))).range

theorem tag_good (hw : J.Good W) (hp : J.Vec p) (i : Tag ι κ) :
    (J.extension E).reg (fun x => (G.affineObject (W x) (p x)).Y i) := by
  have hQ := normQ_good (G.chart_good hw)
  rcases i with (⟨i,j⟩|⟨⟨i,j⟩,⟨k,l⟩⟩)
  · exact ((hQ.apply (G.twist_good hp)).map flat.toLinearMap) (LinearMap.proj (i,j))
  · exact ((hQ (single i j 1)).map flat.toLinearMap) (LinearMap.proj (k,l))

theorem good (hj : J.Glues) (hw : J.Good W) (hp : J.Vec p) :
    Object.Good J (fun x => G.affineObject (W x) (p x)) := by
  have hy := G.tag_good hw hp
  refine ⟨hj,hy,?_,J.fixed (LinearMap.snd K (Matrix ι κ K) K),fun i a => (J.extension E).const _⟩
  let U (i : ι × κ) (x : X) := (G.ground (normQ (G.chart (W x))) (p x)).toSubalgebra.toSubmodule.comap
    (G.observation i)
  have hu (i) : J.Good (U i) :=
    hj.subfield (f := fun _ => G.observation i) hy (fun a => (J.extension E).const _)
  have hs := good_all (fun x => ⨅ i, U i x) U hu (fun _ _ => Submodule.mem_iInf _)
  have hd : J.Hom (fun x => diff (p x)) :=
    fun a => (J.constant a.1).sub (hp.smul (J.const a.2))
  exact (hw.comap hd).inf hs

end IET.Split.Frames.Generic
end
