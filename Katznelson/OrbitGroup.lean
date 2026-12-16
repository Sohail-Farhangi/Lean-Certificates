module
public import Katznelson.Thresholds
public import Katznelson.Haar

/-! Translations on the compact closure of a cyclic subgroup. -/
@[expose] public section
noncomputable section
namespace Katznelson.Rotations
open Set TopologicalSpace Filter Topology MeasureTheory
open scoped BoundedContinuousFunction


variable {G : Type} [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]

def byStep (a : G) : System G where
  run n x := n • a + x
  zero x := by rw [zero_smul,zero_add]
  add n m x := by rw [add_smul,add_assoc]
  cont _ := continuous_const.add continuous_id

theorem dense_minimal {a : G} (hd : DenseRange (fun n : ℤ => n • a)) :
    (byStep a).Minimal := by
  intro x U ho hn
  obtain ⟨y,hy⟩ := hn
  have he : (((fun v : G => v+x) ⁻¹' U)).Nonempty :=
    ⟨y-x,by simpa only [mem_preimage,sub_add_cancel]⟩
  obtain ⟨_,hv,n,rfl⟩ := dense_iff_inter_open.mp hd _
    (ho.preimage (continuous_id.add continuous_const)) he
  exact ⟨n,hv⟩

abbrev carrier (a : G) := (AddSubgroup.zmultiples a).topologicalClosure

def generator (a : G) : carrier a :=
  ⟨a,AddSubgroup.le_topologicalClosure _ (AddSubgroup.mem_zmultiples a)⟩


theorem generates (a : G) : DenseRange (fun n : ℤ => n • generator a) := by
  intro x
  apply closure_subtype.mpr
  refine closure_mono (s := (AddSubgroup.zmultiples a : Set G)) ?_ x.property
  intro y hy
  obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
  exact ⟨k • generator a,⟨k,rfl⟩,AddSubgroup.coe_zsmul _ _ _⟩

theorem compact [CompactSpace G] (a : G) : CompactSpace (carrier a) :=
  isCompact_iff_compactSpace.mp (AddSubgroup.zmultiples a).isClosed_topologicalClosure.isCompact

variable [MeasurableSpace G] [BorelSpace G] [MetrizableSpace G]

theorem shift_integral (μ : ProbabilityMeasure G) (f : G →ᵇ ℝ) :
    Continuous (fun g : G => ∫ x, f (g+x) ∂(μ : Measure G)) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
    (Eventually.of_forall fun v => (f.continuous.comp
      (continuous_const.add continuous_id : Continuous (fun y : G => v+y))).aestronglyMeasurable)
    (Eventually.of_forall fun _ => ae_of_all _ fun _ => f.norm_coe_le_norm _)
    (integrable_const _) (ae_of_all _ fun y => (f.continuous.comp
      (continuous_id.add continuous_const : Continuous (fun u : G => u+y))).tendsto g)

theorem invariant {a : G} (hd : DenseRange (fun n : ℤ => n • a))
    (μ : ProbabilityMeasure G) (hi : (byStep a).InvariantLaw μ) :
    (μ : Measure G).IsAddLeftInvariant := by
  constructor
  intro g
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (show Continuous (fun x : G => g+x) from continuous_const.add continuous_id).measurable.aemeasurable
    f.continuous.aestronglyMeasurable]
  refine hd.induction_on (p := fun u => (∫ x, f (u+x) ∂(μ : Measure G)) =
    ∫ x, f x ∂(μ : Measure G)) g (isClosed_eq (shift_integral μ f) continuous_const) ?_
  intro n
  have h := integral_map (hi n).measurable.aemeasurable
    (μ := (μ : Measure G)) (f := f) f.continuous.aestronglyMeasurable
  rw [(hi n).map_eq] at h
  exact h.symm


variable [CompactSpace G]

def whole (G : Type) [TopologicalSpace G] [CompactSpace G] [Nonempty G] :
    PositiveCompacts G := ⟨⟨univ,isCompact_univ⟩,by simp⟩

theorem haar_eq {a : G} (hd : DenseRange (fun n : ℤ => n • a))
    (μ : ProbabilityMeasure G) (hi : (byStep a).InvariantLaw μ) :
    (μ : Measure G) = Measure.addHaarMeasure (whole G) := by
  have : (μ : Measure G).IsAddLeftInvariant := invariant hd μ hi
  let ν := Measure.addHaarMeasure (whole G)
  have : IsProbabilityMeasure ν := ⟨Measure.addHaarMeasure_self (K₀ := whole G)⟩
  have he := Measure.isAddLeftInvariant_eq_smul (μ : Measure G) ν
  have h₁ := congrArg (fun ρ : Measure G => ρ univ) he
  simp [Measure.smul_apply] at h₁
  exact he.trans (by rw [h₁.symm,one_smul])


theorem one_boundary {a : G} (hd : DenseRange (fun n : ℤ => n • a)) :
    Nonempty ((byStep a).Boundary ↪ Fin 1) := by
  refine ⟨⟨fun _ => 0,fun μ ν _ => ?_⟩⟩
  exact Subtype.ext (ProbabilityMeasure.toMeasure_injective
    ((haar_eq hd μ.val μ.property.1).trans (haar_eq hd ν.val ν.property.1).symm))

end Katznelson.Rotations
end
