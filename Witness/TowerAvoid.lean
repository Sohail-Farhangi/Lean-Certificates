module
public import Witness.Displace
/-! One large avoiding event works for *any* placement errors. -/
@[expose] public section
noncomputable section
namespace Witness.Tower
open MeasureTheory Set Filter
variable {X : Type*} [MeasurableSpace X] {C : Clock X}
  {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ}

structure SpaceRoom (C : Clock X) (T : ℕ → Tile) (ε : ℕ → ℝ) (η : ℝ) : Prop where
  places : Placed C T ε (η/8)
  heights : Budget (fun j => 1/(C.P j : ℝ)) (η/8)

namespace Plan
variable (B : Plan C)

def retained (T : ℕ → Tile) : Set X :=
  {x | B.regular x} ∩ ((⋂ j, B.core 2 j) ∩ (⋂ j, C.good T j))

theorem retained_meas : MeasurableSet (B.retained T) :=
  B.regular_meas.inter ((MeasurableSet.iInter (B.core_meas 2)).inter
    (MeasurableSet.iInter (C.good_meas T)))

theorem safe_mass (h : SpaceRoom C T ε η) :
    1 - 5*(η/8) < C.R.measure.real (⋂ j, B.core 2 j) := by
  have he := (h.heights.scale (by norm_num : (0 : ℝ) < 2*(↑(2 : ℕ) : ℝ)+1)).good
    (B.core_meas 2) (B.core_mass 2)
  norm_num at he
  linarith [he.1]

theorem retained_mass (h : SpaceRoom C T ε η) (hη : 0 < η) :
    1 - 2*η < C.R.measure.real (B.retained T) := by
  let A := ⋂ j, B.core 2 j
  let D := ⋂ j, C.good T j
  have he : B.retained T =ᵐ[C.R.measure] A ∩ D := by
    filter_upwards [B.ae_regular h.heights] with x hx
    exact propext ⟨fun hx' => hx'.2,fun hx' => ⟨hx,hx'⟩⟩
  rw [measureReal_congr he]
  have hu := measureReal_mono (μ := C.R.measure) (subset_univ (A ∪ D))
  rw [probReal_univ] at hu
  have eq := measureReal_union_add_inter (μ := C.R.measure) (s := A) (t := D)
    (MeasurableSet.iInter (C.good_meas T))
  have hA : 1-5*(η/8) < C.R.measure.real A := B.safe_mass h
  have hD : 1-2*(η/8) < C.R.measure.real D := h.places.many.1
  linarith

theorem avoids (h : SpaceRoom C T ε η) (hη : 0 < η) :
    ∃ A, Avoids (B.system T) (along T C.P) η A := by
  refine ⟨(B.retained T) ×ˢ {0}, B.retained_meas.prod (measurableSet_singleton _),?_,?_⟩
  · change 1/2 - η < (C.R.measure.prod coin).real _
    rw [measureReal_prod_prod,coin_point]
    linarith [B.retained_mass h hη]
  · intro n hn
    apply eq_empty_of_forall_notMem
    rintro p ⟨⟨⟨hx,hs,hg⟩,ha⟩,hb⟩
    change p.2 = 0 at ha
    have he : (advance (B.system T) n p).2 = 0 := hb.2
    rw [B.avoid_point T (p := p) hx (mem_iInter.mp hs) (mem_iInter.mp hg) hn,ha] at he
    exact (show (1 : ZMod 2) + 0 ≠ 0 by decide) he

theorem eventual_core (h : SpaceRoom C T ε η) (m : ℕ) :
    ∀ᵐ x ∂C.R.measure, ∀ᶠ j in atTop, x ∈ B.core m j :=
  (B.ae_regular h.heights).mono fun _ hx => hx m

end Plan
end Witness.Tower
