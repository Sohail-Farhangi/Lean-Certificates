module
public import Witness.TowerAvoid
/-! Placement constant on copies of a full word. -/
@[expose] public section
noncomputable section
namespace Witness.Tower
open MeasureTheory Set Filter

def flat (T : Tile) : Offsets where
  e i := if i/T.len % 3 = 2 then 1 else 0
  small i := by split <;> decide
  first := by simp

theorem flat_error {i d r : ℕ} {T : Tile} (hi : i ∈ T.copies r) (hd : d ∈ T.moves) :
    (flat T).error i d = 1 := by
  have he := (T.copies_flip hi hd).2.2
  simp [Offsets.error,flat,he]

variable {X : Type*} [MeasurableSpace X] {C : Clock X}
  {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ}

def rigidPlan (C : Clock X) (T : ℕ → Tile) := Plan.cuts C (fun j => flat (T j))

namespace Plan
theorem swap_preserves (B : Plan C) (T : ℕ → Tile) :
    MeasurePreserving swap (B.system T).measure (B.system T).measure :=
  swap_measure C.R.measure

theorem good_both (B : Plan C) (h : SpaceRoom C T ε η) :
    ∀ᵐ p ∂(B.system T).measure, B.regular p.1 ∧
      ∀ᶠ j in atTop, p.1 ∈ B.core 2 j ∧ p.1 ∈ C.good T j := by
  have hm : MeasurePreserving Prod.fst (B.system T).measure C.R.measure :=
    measurePreserving_fst (ν := coin)
  filter_upwards [hm.quasiMeasurePreserving.ae (B.ae_regular h.heights),
    hm.quasiMeasurePreserving.ae h.places.many.2] with p hr hg
  exact ⟨hr,(hr 2).and hg⟩
end Plan

theorem flat_flip (h : SpaceRoom C T ε η) :
    FlipLimit ((rigidPlan C T).system T) swap (along T C.P) := by
  let B := rigidPlan C T
  have ht : StrongFlip (B.system T).koopmanRep (pull (B.swap_preserves T) swap_twice)
      (along T C.P) := by
    refine strong_of_tests B.obs_exhausts (B.swap_preserves T) swap_twice ?_
    intro k
    filter_upwards [B.good_both h] with p hp
    apply via_along
    filter_upwards [eventually_ge_atTop k,hp.2] with j hj hg
    intro d hd
    have hu := B.compare T (p := p) hj hp.1 hg.1 hg.2 hd
    have he : (B.E j).error (C.digit j p.1) d = 1 :=
      flat_error (r := C.radix j) hg.2 hd
    rwa [he,(B.system T).act_one] at hu
  exact ⟨B.swap_preserves T,swap_twice,B.swap_commutes T,ht,
    ht.doubles (pull_involutive _ _)⟩

end Witness.Tower
