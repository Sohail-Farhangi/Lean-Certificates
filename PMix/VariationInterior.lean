module

public import PMix.VariationAddress

/-! # Eventual agreement with a common local translation -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set MeasureTheory Filter PMix.Variation
open scoped Topology
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]

namespace Board
namespace Rows
variable {B : Board e n} (C : B.Rows)


theorem local_slide {p : C.Points} (hp : C.chart.Interior p) :
    ∀ᶠ t in 𝓝 (0:ℝ), C.read (C.H.move t p) = C.read p + (t,0) := by
  obtain ⟨i,x,y,hx,hy,rfl⟩ := hp
  have h : Tendsto (fun t : ℝ ↦ x+t) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun t : ℝ ↦ x+t) := continuous_const.add continuous_id
    simpa only [add_zero] using hc.tendsto 0
  have hu := Ioo_subset_Ico_self hx
  have hv := Ioo_subset_Ico_self hy
  filter_upwards [h.eventually (Ioo_mem_nhds hx.1 hx.2)] with t ht
  change C.read (C.H.move t (C.put (B.L i + x) y)) = C.read (C.put (B.L i + x) y) + _
  have hw := Ioo_subset_Ico_self ht
  rw [C.along hu hw hv,C.on_tile hw hv,C.on_tile hu hv]
  exact Prod.ext (add_assoc _ _ _).symm (add_zero _).symm

theorem pair_slide {p : C.Pair} (ha : C.chart.Interior p.1) (hb : C.chart.Interior p.2) :
    ∀ᶠ t in 𝓝 (0:ℝ), C.address (Prod.map (C.H.move t) (C.H.move t) p) =
      slide t (C.address p) := by
  filter_upwards [C.local_slide ha,C.local_slide hb] with t hu hv
  simp only [address,delta,Prod.map_fst,Prod.map_snd,hu,hv,add_sub_add_right_eq_sub]
  rfl

end Rows
end Board
end PMix.Sectors
