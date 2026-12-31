module

public import PCoeff.FabricRecurrent
public import PCoeff.FabricSnapshots
public import PMix.TraceHit
public import PMix.TraceCriterion
public import PMix.TraceFits
public import PMix.TraceShared
public import PMix.TraceVaries
public import PMix.TraceStrip

/-! # Common strip traces imply countable height offsets -/
@[expose] public section
noncomputable section

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {k : ℕ} (C : Sheet k) {ν : Measure C.Pair}

instance fieldCount (C : Sheet k) : Countable C.field := C.countable

theorem change_vertical (t : ℝ) (p : C.Pair) :
    C.dy (C.V.together.move t p) - C.dy p ∈ C.field := by
  convert C.field.sub_mem (C.v_jump t p.2).2 (C.v_jump t p.1).2 using 1
  change ((C.read (C.V.move t p.2)).2 - (C.read (C.V.move t p.1)).2) -
    ((C.read p.2).2 - (C.read p.1).2) = _
  ring

theorem heights_from_hit (he : C.VErgodic ν)
    {Z : Set ℝ} (hz : Z.Countable) (hh : ∃ᶠ p in ae ν, C.dy p ∈ Z) :
    ∃ D : Set ℝ, D.Countable ∧ ∀ᵐ p ∂ν, C.dy p ∈ D := by
  let D := ⋃ a : C.field, (fun t : ℝ ↦ t + a.val) '' Z
  have hD : D.Countable := countable_iUnion fun _ ↦ hz.image _
  have hadd {u v : ℝ} (h : v-u ∈ C.field) (hu : u ∈ D) : v ∈ D := by
    obtain ⟨a,x,hx,rfl⟩ := mem_iUnion.mp hu
    exact mem_iUnion.mpr ⟨⟨v-x,by convert C.field.add_mem h a.property using 1; ring⟩,x,hx,
      add_sub_cancel _ _⟩
  have hm : MeasurableSet (C.dy ⁻¹' D) := hD.measurableSet.preimage C.mdy
  refine ⟨D,hD,?_⟩
  have hv (t : ℝ) : Prod.map (C.V.move t) (C.V.move t) ⁻¹' (C.dy ⁻¹' D) =ᵐ[ν]
      C.dy ⁻¹' D := by
    refine Eventually.of_forall fun p ↦ propext ?_
    change C.dy (C.V.together.move t p) ∈ D ↔ C.dy p ∈ D
    exact ⟨hadd (by rw [← neg_sub]; exact C.field.neg_mem (C.change_vertical t p)),
      hadd (C.change_vertical t p)⟩
  rcases he _ hm.nullMeasurableSet hv with h | h
  · exact h
  exact False.elim (hh (h.mono fun p hp h₀ ↦ hp
    (mem_iUnion.mpr ⟨0,_,h₀,add_zero _⟩)))


end PMix.Fixed.Fabric.Sheet
end

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {k : ℕ} (C : Sheet k) {ν : Measure C.Pair}

open PMix.Trace

theorem heights_from_trace (he : C.VErgodic ν)
    {ι α : Type*} [Countable ι] [TopologicalSpace α] [T1Space α]
    {G : ι → ℝ → α} {F : C.Points → ℝ → α}
    (h : ∀ᵐ p ∂ν, Fits G F (fun x ↦ (C.read x).2) p.1 ∧
      Fits G F (fun x ↦ (C.read x).2) p.2 ∧ F p.1 = F p.2 ∧ Continuous (F p.1))
    (hne : ∃ᶠ p in ae ν, ∃ s t, s < t ∧ F p.1 s ≠ F p.1 t) :
    ∃ D : Set ℝ, D.Countable ∧ ∀ᵐ p ∂ν, C.dy p ∈ D := by
  refine C.heights_from_hit he (offsets_countable G) ?_
  refine (hne.and_eventually h).mono ?_
  rintro p ⟨⟨s,t,hs,ht⟩,hp,hq,heq,hc⟩
  exact same (h := fun x : C.Points ↦ (C.read x).2) (x := p.1) (y := p.2) hp hq heq hc hs ht


end PMix.Fixed.Fabric.Sheet
end

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {k : ℕ} (C : Sheet k) {ν : Measure C.Pair}

open PMix.Trace PMix.RoofMap
variable {ι α : Type*} [Nonempty α]

theorem fits_vertical (tag : Strip C.w → ι) (G : ι → ℝ → α) {f : C.Points → α}
    (hf : ∀ p, f p = G (tag p.val.1) p.val.2) (p : C.Points) :
    Fits (showTape (K := C.field) G) (fun u t ↦ f (C.V.move t u)) (fun u ↦ (C.read u).2) p := by
  intro a b
  obtain ⟨E,hE⟩ := C.upMap.playback (K := C.field) (fun x ↦ C.kr x.val.1) tag G p.val.1 a b
  refine ⟨E,fun t ht ↦ ?_⟩
  have he : C.V.move (t - (C.read p).2) p = C.upMap.project (p.val.1,t) := by
    rw [V,realize_time]
    change C.upMap.project (p.val.1,p.val.2 + (t-p.val.2)) = _
    rw [add_sub_cancel]
  change f (C.V.move (t - (C.read p).2) p) = _
  rw [he,hf]
  exact hE t ht


end PMix.Fixed.Fabric.Sheet
end

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {k : ℕ} (C : Sheet k) {ν : Measure C.Pair}

variable {α : Type*} [TopologicalSpace α] [T2Space α] {f : C.Points → α}

theorem common_orbits
    (vp : ∀ b, MeasurePreserving (C.V.together.move b) ν ν)
    (hc : ∀ᵐ p ∂ν, Continuous (fun t ↦ f (C.V.move t p.1)) ∧
      Continuous (fun t ↦ f (C.V.move t p.2)))
    (he : ∀ᵐ p ∂ν, f p.1 = f p.2) :
    ∀ᵐ p ∂ν, (fun t ↦ f (C.V.move t p.1)) = (fun t ↦ f (C.V.move t p.2)) := by
  have hq : ∀ᵐ p ∂ν, ∀ q : ℚ, f (C.V.move q p.1) = f (C.V.move q p.2) :=
    ae_all_iff.mpr fun q ↦ (vp q).quasiMeasurePreserving.ae he
  filter_upwards [hq,hc] with p hp ht
  exact Rat.denseRange_cast.equalizer ht.1 ht.2 (funext hp)


end PMix.Fixed.Fabric.Sheet
end

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {k : ℕ} (C : Sheet k) {ν : Measure C.Pair}

variable {α : Type*} [MeasurableSpace α] [MeasurableSpace.CountablySeparated α]
  [Nonempty α] {f : C.Points → α}

theorem varies (he : C.VErgodic ν) (hf : Measurable f)
    (hn : ¬ ∃ c, ∀ᵐ p ∂ν, f p.1 = c) :
    ∃ᶠ p in ae ν, ∃ s t, s < t ∧ f (C.V.move s p.1) ≠ f (C.V.move t p.1) := by
  by_contra hh
  have h := not_frequently.mp hh
  apply hn
  change ∃ c, (f ∘ Prod.fst : C.Pair → α) =ᵐ[ν] Function.const C.Pair c
  refine exists_eventuallyEq_const_of_forall_separating MeasurableSet
    (fun U hU ↦ he _ (hU.preimage (hf.comp measurable_fst)).nullMeasurableSet ?_)
  intro t
  filter_upwards [h] with p hp
  have hc : f (C.V.move t p.1) = f (C.V.move 0 p.1) := by
    rcases lt_trichotomy t 0 with h₁|h₁|h₁
    · exact Classical.byContradiction fun he' ↦ hp ⟨_,_,h₁,he'⟩
    · rw [h₁]
    · exact Classical.byContradiction fun he' ↦ hp ⟨_,_,h₁,Ne.symm he'⟩
  rw [C.V.zero] at hc
  apply propext
  change f (C.V.move t p.1) ∈ U ↔ f p.1 ∈ U
  rw [hc]


end PMix.Fixed.Fabric.Sheet
end

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {k : ℕ} (C : Sheet k) {ν : Measure C.Pair}

open PMix.Trace PMix.RoofMap
variable {ι α : Type*} [Nonempty α]

variable [Countable ι] [MeasurableSpace α] [MeasurableSpace.CountablySeparated α]
  [TopologicalSpace α] [T2Space α] {f : C.Points → α}

theorem strip_offsets (he : C.VErgodic ν)
    (vp : ∀ b, MeasurePreserving (C.V.together.move b) ν ν)
    (tag : Strip C.w → ι) (G : ι → ℝ → α)
    (hs : ∀ p, f p = G (tag p.val.1) p.val.2) (hf : Measurable f)
    (hc : ∀ᵐ p ∂ν, Continuous (fun t ↦ f (C.V.move t p.1)) ∧
      Continuous (fun t ↦ f (C.V.move t p.2)))
    (hn : ¬ ∃ c, ∀ᵐ p ∂ν, f p.1 = c)
    (h : ∀ᵐ p ∂ν, f p.1 = f p.2) :
    ∃ D : Set ℝ, D.Countable ∧ ∀ᵐ p ∂ν, C.dy p ∈ D := by
  refine C.heights_from_trace he (G := showTape (K := C.field) G)
    (F := fun u t ↦ f (C.V.move t u)) ?_ (C.varies he hf hn)
  filter_upwards [hc,C.common_orbits vp hc h] with p hp hh
  exact ⟨C.fits_vertical tag G hs _,C.fits_vertical tag G hs _,hh,hp.1⟩


end PMix.Fixed.Fabric.Sheet
end
