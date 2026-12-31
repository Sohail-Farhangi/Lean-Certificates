module

public import PCoeff.FabricPotential

/-! # From countable vertical offsets to countable planar offsets -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

namespace Sheet
variable (C : Sheet k)

open PMix.Variation PMix.Observation


variable (hs : Edge.Separated C.row (height C.row C.z))

def dx (p : C.Pair) := (C.read p.2).1 - (C.read p.1).1
def dy (p : C.Pair) := (C.read p.2).2 - (C.read p.1).2

def correction (p : C.Pair) := C.dx p - Period.potential C.r C.v (C.dy p)

include hs in
theorem correct (p : C.Pair) (s : ℝ) :
    C.correction (Prod.map (C.V.move s) (C.V.move s) p) = C.correction p := by
  obtain ⟨c,hc,hc'⟩ := C.common_period p.1 s
  obtain ⟨d,hd,hd'⟩ := C.common_period p.2 s
  let q := Prod.map (C.V.move s) (C.V.move s) p
  have h : C.dy q - C.dy p = Period.coord C.r (d-c) := by
    simp only [q,dy,Prod.map_fst,Prod.map_snd,map_sub,← hd,← hc]
    ring
  have hu := C.potential_sub hs h
  rw [map_sub,← hd',← hc'] at hu
  change C.dx q - _ = C.dx p - _
  have hq : C.dx q = (C.read (C.V.move s p.2)).1 - (C.read (C.V.move s p.1)).1 := rfl
  rw [hq,dx]
  linarith

theorem mdx : Measurable C.dx :=
  (C.read_meas.fst.comp measurable_snd).sub (C.read_meas.fst.comp measurable_fst)

theorem mdy : Measurable C.dy :=
  (C.read_meas.snd.comp measurable_snd).sub (C.read_meas.snd.comp measurable_fst)

theorem correction_meas {ν : Measure C.Pair} {D : Set ℝ} (hD : D.Countable)
    (hd : ∀ᵐ p ∂ν, C.dy p ∈ D) : AEMeasurable C.correction ν := by
  have := hD.to_subtype
  obtain ⟨f,hf,he⟩ := (MeasurableEmbedding.subtype_coe hD.measurableSet).exists_measurable_extend
    (measurable_of_countable (fun z : D ↦ Period.potential C.r C.v z.val)) (fun _ ↦ ⟨0⟩)
  refine ⟨_,C.mdx.sub (hf.comp C.mdy),?_⟩
  filter_upwards [hd] with p hp
  exact congrArg (C.dx p - ·) (congrFun he (⟨_,hp⟩ : D)).symm

/-- Ergodicity for the simultaneous vertical flow, not for each time separately. -/
def VErgodic (ν : Measure C.Pair) : Prop :=
  ∀ s : Set C.Pair, NullMeasurableSet s ν →
    (∀ t, Prod.map (C.V.move t) (C.V.move t) ⁻¹' s =ᵐ[ν] s) →
    (∀ᵐ p ∂ν, p ∈ s) ∨ (∀ᵐ p ∂ν, p ∉ s)

variable {ν : Measure C.Pair} {D : Set ℝ}

include hs
theorem correction_constant (he : C.VErgodic ν) (hD : D.Countable)
    (hd : ∀ᵐ p ∂ν, C.dy p ∈ D) :
    ∃ c, ∀ᵐ p ∂ν, C.correction p = c := by
  have hm := (C.correction_meas hD hd).nullMeasurable
  change ∃ c, C.correction =ᵐ[ν] Function.const C.Pair c
  refine exists_eventuallyEq_const_of_forall_separating
    MeasurableSet (fun U hU ↦ he _ (hm hU) ?_)
  intro t
  exact Eventually.of_forall fun p ↦ propext (by
    simp only [Set.mem_preimage,C.correct hs])

theorem displacement_set (he : C.VErgodic ν) (hD : D.Countable)
    (hd : ∀ᵐ p ∂ν, C.dy p ∈ D) :
    ∃ S : Set (ℝ × ℝ), S.Countable ∧ ∀ᵐ p ∂ν, C.read p.2 - C.read p.1 ∈ S := by
  obtain ⟨c,hc⟩ := C.correction_constant hs he hD hd
  refine ⟨_,hD.image (fun y ↦ (c + Period.potential C.r C.v y,y)),?_⟩
  filter_upwards [hd,hc] with p hp h
  exact ⟨C.dy p,hp,Prod.ext (sub_eq_iff_eq_add.mp h).symm rfl⟩


end Sheet

end Fabric

end PMix.Fixed
