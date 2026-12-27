module
public import Szemeredi.GraphFields
public import Szemeredi.GraphReduction

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # The level obtained from nested subfields -/

namespace Suffix.Fields

variable {k d a : ℕ} {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    {μ : ProbabilityMeasure (ShiftSpace k)} (P : Fields Ω μ d a)

theorem intertwine {f : Ω → W} {T : Ω → Ω} {U : W → W} {η : Measure Ω} {ν : Measure W}
    (hf : MeasurePreserving f η ν) (ht : MeasurePreserving T η η) (hu : Measurable U)
    (he : ∀ z, f (T z) = U (f z)) : MeasurePreserving U ν ν := by
  refine ⟨hu,?_⟩
  rw [← hf.map_eq,Measure.map_map hu hf.measurable,
    show U ∘ f = f ∘ T from (funext he).symm,← Measure.map_map hf.measurable ht.measurable,
    ht.map_eq]

theorem coord_mp (j : Face d) : MeasurePreserving (fun z => P.name z j)
    (P.ρ : Measure Ω) (P.diagram.marg j : Measure (FaceCode k)) :=
  (P.diagram.href j).comp P.name_ref

def rep : Axes k →* P.diagram.Maps where
  toFun g j := ⟨scroll g,intertwine (P.coord_mp j) (P.ref g) (scroll_meas g)
    (fun z => P.name_equiv z j g)⟩
  map_one' := by
    funext j
    apply Endo.ext
    intro y
    change scroll 1 y = y
    ext h n
    simp [scroll]
  map_mul' g h := by
    funext j
    apply Endo.ext
    intro y
    change scroll (g*h) y = scroll g (scroll h y)
    ext r n
    simp [scroll,mul_assoc]

theorem acts (g : Axes k) :
    Measurable (P.diagram.applyMaps (P.rep g)) :=
  measurable_pi_iff.mpr fun j => (scroll_meas g).comp (measurable_pi_apply j)

theorem act_name (g : Axes k) (z : Ω) :
    P.name (P.T g z) = P.diagram.applyMaps (P.rep g) (P.name z) :=
  funext fun j => P.name_equiv z j g

def exterior : Exterior P.diagram a where
  rep := P.rep
  ref g := intertwine P.name_ref (P.ref g) (P.acts g) (P.act_name g)
  wit g := intertwine P.name_wit (P.wit g) (P.acts g) (P.act_name g)
  equiv g i := by
    change ∀ᵐ y ∂(P.diagram.marg (opposite i) : Measure _),
      P.read i (scroll g y) = outside k a g (P.read i y)
    have h := P.coord_mp (opposite i)
    rw [← h.map_eq]
    apply (ae_map_iff h.measurable.aemeasurable (measurableSet_eq_fun
      ((P.read_meas i).comp (scroll_meas g))
      ((continuous_symShift _).measurable.comp (P.read_meas i)))).mpr
    filter_upwards [P.equiv g i] with z hz
    change P.read i (scroll g (P.name z (opposite i))) = outside k a g (P.read i (P.name z (opposite i)))
    rw [← P.name_equiv,P.read_name,P.read_name,hz]

theorem rows_name (i : Fin d) (z : Ω) :
    P.diagram.rows (P.name z) i = P.row i z := P.read_name i z

def diagonal (i : Fin d) : P.diagram.Diagonal μ where
  x z := P.diagram.rows z i
  mp := by
    have hm : Measurable (fun z => P.diagram.rows z i) := (measurable_pi_apply i).comp P.diagram.rows_meas
    refine ⟨hm,?_⟩
    rw [← P.name_wit.map_eq,Measure.map_map hm P.name_meas,← P.mp.map_eq]
    exact Measure.map_congr (P.diag.mono fun z hz => (P.rows_name i z).trans (hz i))
  equal := by
    rw [← P.name_wit.map_eq]
    have hm (j : Fin d) : Measurable (fun z => P.diagram.rows z j) :=
      (measurable_pi_apply j).comp P.diagram.rows_meas
    have ha : MeasurableSet {z | ∀ j, P.diagram.rows z j = P.diagram.rows z i} := by
      rw [ofPred_forall]
      exact MeasurableSet.iInter fun j => measurableSet_eq_fun (hm j) (hm i)
    apply (ae_map_iff P.name_meas.aemeasurable ha).mpr
    exact P.diag.mono fun z hz j => by rw [P.rows_name,P.rows_name,hz i,hz j]

def level (i : Fin d) : Level P.diagram μ a :=
  ⟨rfl,P.hierarchy,P.diagonal i,P.exterior⟩

theorem reached {p : Ultrafilter Gamma} (i : Fin d)
    (hv : valid P.diagram p a 0) : Reached μ p a d :=
  ⟨FaceCode k,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,P.diagram,⟨P.level i⟩,hv⟩

end Suffix.Fields
end Szemeredi.Graph
