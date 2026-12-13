module

public import Szemeredi.MixedDefs

/-!
# The nonparadoxical envelope in the orbit-closure formulation

An ordinary orbit closure records both zero and one entries. A measure on that
closed subspace is represented by a law on the hereditary hull giving the
ordinary orbit closure full measure.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Szemeredi
namespace Envelope

variable {G : Type*} [Group G]

/-- A pattern with both its positive and negative coordinates specified. -/
def exactOrbit (D : Set G) : Set (G → Bool) :=
  {x | ∀ F : Finset G, ∃ t : G, ∀ a ∈ F, x a = D.boolIndicator (a * t)}

/-- The formulation using finite windows agrees with the ordinary orbit closure. -/
theorem exactOrbit_eq (D : Set G) : exactOrbit D =
    closure (range (fun t : G => fun a => D.boolIndicator (a * t))) := by
  classical
  apply Subset.antisymm
  · intro x hx
    choose t ht using hx
    have he : Tendsto (fun F : Finset G => fun a => D.boolIndicator (a * t F))
        atTop (𝓝 x) := by
      rw [tendsto_pi_nhds]
      intro a
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ({a} : Finset G)] with F hF
      exact ht F a (hF (Finset.mem_singleton_self _))
    exact mem_closure_of_tendsto he (Eventually.of_forall fun F => mem_range_self _)
  · intro x hx F
    let W := {y : G → Bool | ∀ a ∈ F, y a = x a}
    have ho : IsOpen W := by
      have hw : W = ⋂ a ∈ F, {y : G → Bool | y a = x a} := by ext y; simp [W]
      rw [hw]
      exact isOpen_biInter_finset fun a _ =>
        (isClopen_discrete ({x a} : Set Bool)).isOpen.preimage
          (show Continuous (fun y : G → Bool => y a) from continuous_apply a)
    obtain ⟨_, hy, t, rfl⟩ := mem_closure_iff.mp hx W ho (fun _ _ => rfl)
    exact ⟨t, fun a ha => (hy a ha).symm⟩

theorem exactOrbit_closed (D : Set G) : IsClosed (exactOrbit D) :=
  (exactOrbit_eq D).symm ▸ isClosed_closure

theorem exactOrbit_subset (D : Set G) : exactOrbit D ⊆ hull D := by
  intro y hy F hF
  obtain ⟨t, ht⟩ := hy F
  exact ⟨t, fun a ha => (D.mem_iff_boolIndicator _).mpr ((ht a ha).symm.trans (hF a ha))⟩

private theorem avoid {B : Set G} (x : hull B)
    (h : ¬ ∃ t : G, ∀ a, x.val a = true → a * t ∈ B) (F L : Finset G) :
    ∃ t : G, t ∉ L ∧ ∀ a ∈ F, x.val a = true → a * t ∈ B := by
  classical
  push Not at h
  choose b hb hbad using h
  obtain ⟨t,ht⟩ := x.property (F.filter (fun a => x.val a = true) ∪ L.image b) (by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact (Finset.mem_filter.mp ha).2
    · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ha
      exact hb s)
  exact ⟨t, fun htL => hbad t (ht _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem b htL))),
    fun a ha hx => ht a (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha,hx⟩))⟩

variable [Countable G]

/-- In the absence of one global witness, positive patterns have witnesses
outside any finite set. The translated windows can therefore be kept disjoint. -/
theorem exact_realization {B : Set G} (x : hull B) :
    ∃ D ⊆ B, x.val ∈ exactOrbit D := by
  classical
  by_cases hx : ∃ t : G, ∀ a, x.val a = true → a * t ∈ B
  · obtain ⟨t, ht⟩ := hx
    let D := (· * t) '' {a | x.val a = true}
    refine ⟨D, ?_, fun F => ⟨t, fun a _ => ?_⟩⟩
    · rintro _ ⟨a,ha,rfl⟩
      exact ht a ha
    · apply Bool.eq_iff_iff.mpr
      rw [← Set.mem_iff_boolIndicator]
      simp [D]
  obtain ⟨f, hf⟩ := exists_surjective_nat (Finset G)
  let V (n : ℕ) := (Finset.range (n+1)).biUnion f
  let P (j : ℕ × G) := ∀ a ∈ V j.1, x.val a = true → a * j.2 ∈ B
  let R (i j : ℕ × G) := i.1 < j.1 ∧
    ∀ a ∈ V i.1, ∀ b ∈ V j.1, a * i.2 ≠ b * j.2
  have step (s : Finset (ℕ × G)) (_ : ∀ i ∈ s, P i) :
      ∃ j, P j ∧ ∀ i ∈ s, R i j := by
    let n := s.sup Prod.fst + 1
    let L := s.biUnion (fun i =>
      (V i.1 ×ˢ V n).image (fun p => p.2⁻¹ * (p.1 * i.2)))
    obtain ⟨t, ht, hp⟩ := avoid x hx (V n) L
    refine ⟨(n,t), hp, fun i hi => ⟨Nat.lt_succ_of_le (Finset.le_sup hi), ?_⟩⟩
    intro a ha b hb he
    change a * i.2 = b * t at he
    exact ht (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr
      ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, by simp [he]⟩⟩)
  obtain ⟨p, hp, hR⟩ := exists_seq_of_forall_finset_exists P R step
  have hmono : StrictMono (fun n => (p n).1) := fun i j hij => (hR i j hij).1
  let D := {y : G | ∃ n : ℕ, ∃ a ∈ V (p n).1, x.val a = true ∧ a * (p n).2 = y}
  refine ⟨D, ?_, ?_⟩
  · rintro _ ⟨n, a, ha, hxa, rfl⟩
    exact hp n a ha hxa
  intro F
  obtain ⟨n, rfl⟩ := hf F
  refine ⟨(p n).2, ?_⟩
  intro a ha
  have hV : a ∈ V (p n).1 := Finset.mem_biUnion.mpr
    ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le (hmono.id_le n)), ha⟩
  apply Bool.eq_iff_iff.mpr
  rw [← Set.mem_iff_boolIndicator]
  refine ⟨fun h => ⟨n, a, hV, h, rfl⟩, ?_⟩
  rintro ⟨m, b, hb, hxb, he⟩
  rcases lt_trichotomy m n with h | rfl | h
  · exact ((hR m n h).2 b hb a hV he).elim
  · exact (mul_right_cancel he : b = a) ▸ hxb
  · exact ((hR n m h).2 a hV b hb he.symm).elim

/-- A patch is seen by the orbit of almost every point if its measure is positive. -/
private theorem visits {B : Set G} {μ : ProbabilityMeasure (hull B)}
    (he : JointlyErgodic μ) {A : Set (hull B)} (ha : MeasurableSet A) :
    ∀ᵐ x ∂(μ : Measure (hull B)), ∀ᵐ y ∂(μ : Measure (hull B)), y ∈ A → ∃ t : G, shift B t x ∈ A := by
  let U := ⋃ t : G, shift B t ⁻¹' A
  have hu : MeasurableSet U := MeasurableSet.iUnion fun t =>
    ha.preimage (continuous_shift B t).measurable
  have hi (s : G) : shift B s ⁻¹' U = U := by
    ext x
    simp only [U, mem_preimage, mem_iUnion]
    exact ⟨fun ⟨a, ha'⟩ => ⟨a*s, by rwa [shift_mul]⟩,
      fun ⟨a, ha'⟩ => ⟨a*s⁻¹, by rwa [← shift_mul, inv_mul_cancel_right]⟩⟩
  rcases he U hu (fun s => by rw [hi s]) with h | h
  · have h0 : (μ : Measure (hull B)) A = 0 :=
      measure_mono_null (fun x hx => mem_iUnion.mpr ⟨1, by rwa [mem_preimage, shift_one]⟩) h
    exact Eventually.of_forall fun _ =>
      (show ∀ᵐ y ∂(μ : Measure (hull B)), y ∉ A from ae_iff.mpr (by simpa using h0)).mono
        fun _ hy hy' => (hy hy').elim
  · have hall : ∀ᵐ x ∂(μ : Measure (hull B)), x ∈ U := ae_iff.mpr h
    exact hall.mono fun _ hx => Eventually.of_forall fun _ _ => mem_iUnion.mp hx

/-- Ergodicity gives a point whose orbit realizes every finite window of
almost every configuration. -/
theorem typical {B : Set G} {μ : ProbabilityMeasure (hull B)}
    (he : JointlyErgodic μ) :
    ∃ x : hull B, ∀ᵐ y ∂(μ : Measure (hull B)), ∀ F : Finset G, ∃ t : G,
      ∀ a ∈ F, y.val a = x.val (a * t) := by
  let patch (F : Finset G) (p : ↥F → Bool) :=
    {x : hull B | ∀ a : ↥F, x.val a.val = p a}
  have hm (F : Finset G) (p : ↥F → Bool) : MeasurableSet (patch F p) := by
    rw [show patch F p = ⋂ a : ↥F, {x : hull B | x.val a.val = p a} from by ext; simp [patch]]
    apply MeasurableSet.iInter
    intro a
    have hv : Measurable (fun x : hull B => x.val a.val) := measurable_subtype_coe.eval
    exact hv (measurableSet_singleton _)
  have good : ∀ᵐ x ∂(μ : Measure (hull B)), ∀ (F : Finset G) (p : ↥F → Bool),
      ∀ᵐ y ∂(μ : Measure (hull B)), y ∈ patch F p → ∃ t : G, shift B t x ∈ patch F p :=
    ae_all_iff.mpr fun F => ae_all_iff.mpr fun p => visits he (hm F p)
  obtain ⟨x,hx⟩ := good.exists
  refine ⟨x, ae_all_iff.mpr fun F => ?_⟩
  filter_upwards [ae_all_iff.mpr (hx F)] with y hy
  obtain ⟨t, ht⟩ := hy (fun a => y.val a.val) (fun _ => rfl)
  exact ⟨t, fun a ha => (ht ⟨a,ha⟩).symm⟩

theorem supported {B : Set G} {μ : ProbabilityMeasure (hull B)}
    (he : JointlyErgodic μ) :
    ∃ D ⊆ B, ∀ᵐ y ∂(μ : Measure (hull B)), y.val ∈ exactOrbit D := by
  classical
  obtain ⟨x,hx⟩ := typical he
  obtain ⟨D, hD, hd⟩ := exact_realization x
  refine ⟨D, hD, ?_⟩
  filter_upwards [hx] with y hy F
  obtain ⟨t,ht⟩ := hy F
  obtain ⟨u,hu⟩ := hd (F.image (· * t))
  refine ⟨t*u, fun a ha => ?_⟩
  rw [ht a ha, ← mul_assoc]
  exact hu (a*t) (Finset.mem_image_of_mem _ ha)

/-- Nonparadoxical density in the orbit-closure formulation, with value zero
when there are no invariant probability measures on the orbit closure. -/
def npValues (D : Set G) : Set ℝ :=
  {r | ∃ ν : ProbabilityMeasure (hull D), Invariant ν ∧
    (∀ᵐ x ∂(ν : Measure (hull D)), x.val ∈ exactOrbit D) ∧ (ν : Measure (hull D)).real (hit D) = r}

def dnp (D : Set G) : ℝ := sSup (insert 0 (npValues D))

theorem dnp_le (D : Set G) : dnp D ≤ dmp D := by
  apply csSup_le ⟨0, mem_insert _ _⟩
  rintro r (rfl | ⟨ν, hv, _, rfl⟩)
  · exact dmp_nonneg _
  · exact le_dmp ν hv

omit [Countable G] in
theorem le_dnp {D : Set G} {r : ℝ} (hr : r ∈ npValues D) : r ≤ dnp D := by
  refine le_csSup ⟨1, ?_⟩ (mem_insert_of_mem _ hr)
  rintro x (rfl | ⟨ν, _, _, rfl⟩)
  · exact zero_le_one
  · exact measureReal_le_one

/-- Regard a probability carried by the ordinary orbit closure of D
as a law on the smaller hereditary hull of D. -/
theorem restrict_law {B D : Set G} (μ : ProbabilityMeasure (hull B)) (hi : Invariant μ)
    (hd : ∀ᵐ x ∂(μ : Measure (hull B)), x.val ∈ exactOrbit D) :
    (μ : Measure (hull B)).real (hit B) ∈ npValues D := by
  classical
  let f : hull B → hull D :=
    fun x => if hx : x.val ∈ hull D then ⟨x.val,hx⟩ else emptyPoint D
  have fv (x : hull B) (hx : x.val ∈ hull D) : (f x).val = x.val := by
    simp [f,hx]
  have hf : Measurable f := by
    have hfm : (fun x => (f x).val) =
        (fun x : hull B => if x.val ∈ hull D then x.val else (emptyPoint D).val) := by
      funext x
      unfold f
      split <;> rfl
    have hfv : Measurable (fun x => (f x).val) := by
      rw [hfm]
      exact Measurable.ite ((hull_closed D).measurableSet.preimage measurable_subtype_coe)
        measurable_subtype_coe measurable_const
    exact hfv.subtype_mk
  let ν := μ.map f
  have he : ∀ᵐ x ∂(μ : Measure (hull B)), (f x).val = x.val :=
    hd.mono fun x hx => fv x (exactOrbit_subset D hx)
  have hv : Invariant ν := by
    intro s
    have hs := (continuous_shift D s).measurable
    refine ⟨hs, ?_⟩
    have hrel : shift D s ∘ f =ᵐ[(μ : Measure (hull B))] f ∘ shift B s := by
      filter_upwards [he] with x hx
      have hdx : (shift B s x).val ∈ hull D := by
        have h := (shift D s (f x)).property
        change (fun a => (f x).val (a * s)) ∈ hull D at h
        rw [hx] at h
        exact h
      apply Subtype.ext
      simp only [Function.comp_apply, fv _ hdx]
      exact congrArg (fun y : G → Bool => fun a => y (a * s)) hx
    change ((μ : Measure (hull B)).map f).map (shift D s) = (μ : Measure (hull B)).map f
    rw [Measure.map_map hs hf, Measure.map_congr hrel,
      ← Measure.map_map hf (hi s).measurable, (hi s).map_eq]
  refine ⟨ν, hv, ?_, ?_⟩
  · change ∀ᵐ x ∂((μ : Measure (hull B)).map f), x.val ∈ exactOrbit D
    apply ae_map_iff hf.aemeasurable
      ((exactOrbit_closed D).measurableSet.preimage measurable_subtype_coe) |>.mpr
    filter_upwards [hd,he] with x hx hx'
    exact hx'.symm ▸ hx
  · change ((μ : Measure (hull B)).map f).real (hit D) = _
    rw [Measure.real, Measure.map_apply hf (hit_clopen D).isClosed.measurableSet, Measure.real]
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [he] with x hx
    apply propext
    change ((f x).val 1 = true) ↔ (x.val 1 = true)
    rw [hx]

/-- The orbit-closure envelope theorem. The supremum is attained by a subset
of B and by an invariant probability carried by that subset's orbit closure. -/
theorem envelope_attained (B : Set G) :
    ∃ D ⊆ B, dmp B ∈ npValues D ∧ dnp D = dmp B := by
  obtain ⟨μ, hi, hm, he⟩ := attaining B
  obtain ⟨D, hD, hd⟩ := supported he
  have hr := restrict_law μ hi hd
  rw [hm] at hr
  exact ⟨D, hD, hr, le_antisymm ((dnp_le D).trans (dmp_mono hD)) (le_dnp hr)⟩

theorem envelope_max (B : Set G) :
    IsGreatest {r | ∃ D ⊆ B, dnp D = r} (dmp B) := by
  obtain ⟨D, hD, _, hm⟩ := envelope_attained B
  refine ⟨⟨D, hD, hm⟩, ?_⟩
  rintro _ ⟨E, hE, rfl⟩
  exact (dnp_le E).trans (dmp_mono hE)

theorem envelope_sup (B : Set G) :
    dmp B = sSup {r | ∃ D ⊆ B, dnp D = r} :=
  (envelope_max B).csSup_eq.symm

theorem least_monotone_majorant (f : Set G → ℝ) (hm : Monotone f)
    (hf : ∀ D, dnp D ≤ f D) (B : Set G) : dmp B ≤ f B := by
  obtain ⟨D, hD, _, he⟩ := envelope_attained B
  exact he.ge.trans ((hf D).trans (hm hD))

theorem positive_iff (B : Set G) :
    0 < dmp B ↔ ∃ D ⊆ B, ∃ r ∈ npValues D, 0 < r := by
  constructor
  · intro hb
    obtain ⟨D, hD, hr, _⟩ := envelope_attained B
    exact ⟨D, hD, _, hr, hb⟩
  · rintro ⟨D, hD, _, hr, hp⟩
    exact hp.trans_le ((le_dnp hr).trans ((dnp_le D).trans (dmp_mono hD)))

end Envelope
end Szemeredi
