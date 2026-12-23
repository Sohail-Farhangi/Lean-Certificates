module
public import Witness.Pattern
/-! Weighted correlations of cylinder sets. -/
@[expose] public section
noncomputable section
namespace Witness.Tower.Plan
open Filter MeasureTheory Set
open scoped Topology
variable {X : Type*} [MeasurableSpace X] {C : Clock X} {B : Plan C}
    {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ}

theorem Frequency.part_limit {z : ZZ} {a : ℝ} (h : B.Frequency T z a)
    {A : Set (Point X)} (ha : MeasurableSet A) :
    Tendsto (fun p => C.law.real (B.part z p ∩ A)) (blocks T) (𝓝 (a*C.law.real A)) :=
  C.column_limit ha (I := B.cells z) (fun _ => Finset.filter_subset _ _) h

theorem Balanced.weighted (h : B.Balanced T) {D : ZZ → Set (Point X)}
    (hd : ∀ z, MeasurableSet (D z)) :
    Tendsto (fun p => C.law.real (B.combine D p)) (blocks T)
      (𝓝 (5/8*C.law.real (D 1) + (3/16*C.law.real (D step) + 3/16*C.law.real (D step⁻¹)))) := by
  apply ((h.stay.part_limit (hd _)).add
    ((h.up.part_limit (hd _)).add (h.down.part_limit (hd _)))).congr'

  refine .of_forall fun p => ?_
  dsimp only [combine]
  have he (a b : ZZ) (hne : a ≠ b) :
      Disjoint (B.part a p ∩ D a) (B.part b p ∩ D b) :=
    (B.apart hne p).mono inter_subset_left inter_subset_left
  have hm (a : ZZ) := (B.part_meas a p).inter (hd a)
  rw [measureReal_union (disjoint_union_right.mpr
    ⟨he 1 step (by decide),he 1 step⁻¹ (by decide)⟩) ((hm _).union (hm _)),
    measureReal_union (he step step⁻¹ (by decide)) (hm _)]

def short (B : Plan C) (T : ℕ → Tile) (z : ZZ) (p : Point X) :=
  swap ((B.system T).act z p)

theorem short_meas (B : Plan C) (T : ℕ → Tile) (z : ZZ) : Measurable (B.short T z) :=
  (B.swap_preserves T).measurable.comp ((B.system T).preserves z).measurable

theorem Balanced.events (h : B.Balanced T) (hs : SpaceRoom C T ε η)
    {A D : Set (Point X)} (ha : MeasurableSet A) (hd : D ∈ cylinders B.obs) :
    Tendsto (fun g => C.law.real (A ∩ (B.system T).act g ⁻¹' D))
      (times (along T C.P))
      (𝓝 (5/8*C.law.real (A ∩ B.short T 1 ⁻¹' D) +
        (3/16*C.law.real (A ∩ B.short T step ⁻¹' D) +
        3/16*C.law.real (A ∩ B.short T step⁻¹ ⁻¹' D)))) := by

  let E := fun z => A ∩ B.short T z ⁻¹' D
  have hm (z) : MeasurableSet (E z) :=
    ha.inter ((B.obs_exhausts.meas hd).preimage (B.short_meas _ _))
  apply time_limit
  refine law_limit (fun i => ha.inter ((B.obs_exhausts.meas hd).preimage
    ((B.system T).preserves (timeAt C.P i)).measurable))
    (B.combine_meas hm) ?_ (h.weighted hm)
  obtain ⟨k,L,rfl⟩ := hd
  have hb : ∀ᵐ p ∂C.law, B.regular p.1 ∧
      ∀ᶠ j in atTop, p.1 ∈ B.core 2 j ∧ p.1 ∈ C.good T j := B.good_both hs
  filter_upwards [hb] with p hp
  apply blocks_iff.mpr
  filter_upwards [eventually_ge_atTop k,hp.2] with j hj hg
  intro d hD
  rw [B.in_combine]
  change p ∈ A ∧ B.obs k (advance (B.system T) (C.P j*d) p) ∈ L ↔
    p ∈ A ∧ B.obs k (swap ((B.system T).act ((B.E j).error (C.digit j p.1) d) p)) ∈ L
  rw [B.compare T hj hp.1 hg.1 hg.2 hD]
end Witness.Tower.Plan
