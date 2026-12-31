module

public import PCoeff.FabricPairs
public import PMix.VariationPair

/-! # From countable offsets to continuity in variation -/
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


def Interior (p : C.Points) :=
  ∃ i x y, x ∈ Ioo 0 (C.w i) ∧ y ∈ Ioo 0 (C.r i) ∧ p = C.put (C.L i+x) y

theorem interior_ae : ∀ᵐ p ∂C.area, C.Interior p := by
  rw [ae_iff,C.area_apply]
  have hv : volume ((range C.L ×ˢ (univ : Set ℝ)) ∪ (univ ×ˢ ({0} : Set ℝ))) = 0 := by
    change ((volume : Measure ℝ).prod volume) _ = 0
    apply measure_union_null
    · rw [Measure.prod_prod,(countable_range C.L).measure_zero volume,zero_mul]
    rw [Measure.prod_prod,measure_singleton,mul_zero]
  apply measure_mono_null _ hv
  rintro _ ⟨p,hp,rfl⟩
  have hx := p.val.1.property
  have hy := p.property
  rcases hx.1.eq_or_lt with hz|ht
  · left
    exact ⟨⟨p.val.1.val.1,by rw [read,C.top_eq,← hz,add_zero]⟩,mem_univ _⟩
  rcases hy.1.eq_or_lt with hz|hu
  · exact Or.inr ⟨mem_univ _,hz.symm⟩
  exact (hp ⟨p.val.1.val.1,p.val.1.val.2,p.val.2,⟨ht,hx.2⟩,⟨hu,hy.2⟩,
    (C.put_inside p).symm⟩).elim

theorem countable_graphs {ν : Measure (C.Points × C.Points)}
    {D : Set (ℝ × ℝ)} (hD : D.Countable)
    (hd : ∀ᵐ p ∂ν, C.read p.2 - C.read p.1 ∈ D) :
    ∃ F : ℕ → C.Points → C.Points, (∀ n, Measurable (F n)) ∧
      ∀ᵐ p ∂ν, ∃ n, p.2 = F n p.1 := by
  obtain ⟨d,h⟩ := Set.countable_iff_exists_subset_range.mp hD
  obtain ⟨f,hf,he⟩ := C.embed.exists_measurable_extend measurable_id (fun _ ↦ ⟨C.put 0 0⟩)
  refine ⟨fun i z ↦ f (C.read z + d i),fun i ↦ hf.comp (C.read_meas.add measurable_const),?_⟩
  filter_upwards [hd] with p hp
  obtain ⟨j,hj⟩ := h hp
  refine ⟨j,?_⟩
  rw [hj,add_sub_cancel]
  exact (congrFun he p.2).symm

def delta (p : C.Pair) := C.read p.2 - C.read p.1
def address (p : C.Pair) : Graph := (C.delta p,C.read p.1)

theorem mdelta : Measurable C.delta :=
  (C.read_meas.comp measurable_snd).sub (C.read_meas.comp measurable_fst)

theorem address_embed : MeasurableEmbedding C.address := by
  have := C.std
  have hm : Measurable C.address := C.mdelta.prodMk (C.read_meas.comp measurable_fst)
  apply hm.measurableEmbedding
  intro p q he
  have hf : C.read p.1 = C.read q.1 := congrArg Prod.snd he
  have hg : C.read p.2 - C.read p.1 = C.read q.2 - C.read q.1 := congrArg Prod.fst he
  rw [hf] at hg
  exact Prod.ext (C.read_inj hf) (C.read_inj (sub_left_inj.mp hg))

theorem address_ac {ν : Measure C.Pair} (hm : ν.map Prod.fst ≪ C.area)
    {D : Set Plane} (hD : D.Countable) (hd : ∀ᵐ p ∂ν, C.delta p ∈ D) :
    ν.map C.address ≪ (ν.map C.delta).prod volume := by
  apply discrete_ac C.mdelta (C.read_meas.comp measurable_fst) _ hD hd
  rw [← Measure.map_map C.read_meas measurable_fst]
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hz
  rw [Measure.map_apply C.read_meas hs]
  apply hm
  rw [C.area_apply]
  exact measure_mono_null (image_preimage_subset C.read s) hz

theorem local_slide {p : C.Points} (hp : C.Interior p) :
    ∀ᶠ t in 𝓝 (0:ℝ), C.read (C.H.move t p) = C.read p + (t,0) := by
  obtain ⟨i,x,y,hx,hy,rfl⟩ := hp
  have h : Tendsto (fun t : ℝ ↦ x+t) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun t : ℝ ↦ x+t) := continuous_const.add continuous_id
    simpa only [add_zero] using hc.tendsto 0
  have hu := Ioo_subset_Ico_self hx
  have hv := Ioo_subset_Ico_self hy
  filter_upwards [h.eventually (Ioo_mem_nhds hx.1 hx.2)] with t ht
  have hw := Ioo_subset_Ico_self ht
  rw [C.along hu hw hv,C.on_tile hw hv,C.on_tile hu hv]
  exact Prod.ext (add_assoc _ _ _).symm (add_zero _).symm

theorem pair_slide {p : C.Pair} (ha : C.Interior p.1) (hb : C.Interior p.2) :
    ∀ᶠ t in 𝓝 (0:ℝ), C.address (Prod.map (C.H.move t) (C.H.move t) p) =
      slide t (C.address p) := by
  filter_upwards [C.local_slide ha,C.local_slide hb] with t hu hv
  simp only [address,delta,Prod.map_fst,Prod.map_snd,hu,hv,add_sub_add_right_eq_sub]
  rfl

variable {ν : Measure C.Pair} [IsFiniteMeasure ν]

theorem stable_of_countable (ha : ν.map Prod.fst ≪ C.area)
    (hb : ν.map Prod.snd ≪ C.area)
    {D : Set Plane} (hD : D.Countable) (hd : ∀ᵐ p ∂ν, C.delta p ∈ D) :
    Stable ν (fun t ↦ Prod.map (C.H.move t) (C.H.move t)) := by
  have h₁ : QuasiMeasurePreserving Prod.fst ν C.area := ⟨measurable_fst,ha⟩
  have h₂ : QuasiMeasurePreserving Prod.snd ν C.area := ⟨measurable_snd,hb⟩
  apply stable_lift C.address_embed
    (fun t ↦ (C.horizontal_meas t).prodMap (C.horizontal_meas t))
    (fun t ↦ (slide t).continuous.measurable) (slide_stable (C.address_ac ha hD hd))
  filter_upwards [h₁.ae C.interior_ae,h₂.ae C.interior_ae] with p hx hy
  exact C.pair_slide hx hy


end Sheet

end Fabric

end PMix.Fixed
