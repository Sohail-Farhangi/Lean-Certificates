module
public import Revision.UWQuot

/-! An ergodic compact group skew cover supplies the cocycle richness used in (16.2). -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness



open RegisterAction
variable {K : Type} [Group K] [MetricSpace K] [CompactSpace K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] {Z Y : Process}

def skew (Z : Process) (c : ℤ → Z.Y → K) (t : ℤ) (y : Z.Y × K) :=
  (Z.R t y.1, c t y.1 * y.2)

structure GroupCover (Z Y : Process) (K : Type) [Group K] [MeasurableSpace K]
    (ν : Measure K) where
  c : ℤ → Z.Y → K
  meas : ∀ t, Measurable (c t)
  add : ∀ t s z, c (t+s) z = c t (Z.R s z) * c s z
  ergodic : ∀ A B : Set (Z.Y × K), MeasurableSet A → MeasurableSet B →
    0 < (Z.μ.prod ν) A → 0 < (Z.μ.prod ν) B →
    ∃ j : ℤ, 0 < (Z.μ.prod ν) (A ∩ skew Z c j ⁻¹' B)
  π : Z.Y × K → Y.Y
  mp : MeasurePreserving π (Z.μ.prod ν) Y.μ
  intertwine : ∀ t : ℤ, ∀ᵐ y ∂Z.μ.prod ν, π (skew Z c t y) = Y.R t (π y)

namespace GroupCover
variable {ν : Measure K} [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure]
    (p : GroupCover Z Y K ν)

def multiplier : Cocycle Z K where
  C := p.c
  meas t U hu := (p.meas t) hu.measurableSet
  add := p.add
  rich := by
    intro B D hb hd U hu hn
    obtain ⟨u,h⟩ := hn
    have hc : Continuous (fun y : K × K => y.1 * y.2⁻¹) :=
      continuous_fst.mul continuous_snd.inv
    obtain ⟨W,hw,V,hv,hm⟩ := mem_nhds_prod_iff.mp
      (hc.continuousAt (x:=(u,1)) (hu.mem_nhds (by simpa using h)))
    have pos (A : Set Z.Y) (ha : Z.Pos A) (S : Set K) (x : K) (hs : S ∈ 𝓝 x) :
        0 < (Z.μ.prod ν) (A ×ˢ interior S) := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_pos ha.2.ne' (isOpen_interior.measure_pos ν ⟨x,mem_interior_iff_mem_nhds.mpr hs⟩).ne'
    obtain ⟨j,hj⟩ := p.ergodic _ _ (hb.1.prod isOpen_interior.measurableSet)
      (hd.1.prod isOpen_interior.measurableSet) (pos _ hb _ _ hv) (pos _ hd _ _ hw)
    let E := B ∩ Z.R j ⁻¹' D ∩ p.c j ⁻¹' U
    have he : MeasurableSet E := (hb.1.inter ((Z.mp j).measurable hd.1)).inter
      ((p.meas j) hu.measurableSet)
    refine ⟨j,E,⟨he,?_⟩,fun _ h => ⟨h.1.1,h.1.2,h.2⟩⟩
    have ht : (B ×ˢ interior V ∩ skew Z p.c j ⁻¹' (D ×ˢ interior W)) ⊆ E ×ˢ Set.univ := by
      rintro ⟨z,k⟩ ⟨⟨hz,hk⟩,hd',hw'⟩
      have hg : p.c j z * k * k⁻¹ ∈ U := hm (a:=(p.c j z*k,k))
        ⟨interior_subset hw',interior_subset hk⟩
      exact ⟨⟨⟨hz,hd'⟩,by simpa using hg⟩,trivial⟩
    simpa only [Measure.prod_prod,measure_univ,mul_one] using hj.trans_le (measure_mono ht)

def cover : Sections.Cover p.multiplier ν Y := ⟨p.π,p.mp,p.intertwine⟩
end GroupCover

end Katznelson.Lifting
end
