module

public import NilBohr.HKMHigher
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Small cocycles with coefficients in abelian Lie groups

Only an additive local uniformization at the identity is needed. This
includes tori with any discrete group of components. The neighborhood
used for smallness is independent of the compact system.
-/

@[expose] public section

namespace NilBohr.HKM

open Set Function Filter FiberRecurrence Face Topology

variable {X A ι : Type} {d : ℕ} [AddCommGroup A] [TopologicalSpace A]

/-- A local additive uniformization by a real vector space. -/
structure LocalChart (A : Type) [AddCommGroup A] [TopologicalSpace A] (ι : Type) where
  q : (ι → ℝ) →+ A
  continuous : Continuous q
  e : OpenPartialHomeomorph (ι → ℝ) A
  source : 0 ∈ e.source
  agree : (q : (ι → ℝ) → A) = e

noncomputable def LocalChart.torus (ι : Type) [Finite ι] :
    LocalChart (ι → UnitAddCircle) ι where
  q := {
    toFun := fun v i => (v i : UnitAddCircle)
    map_zero' := rfl
    map_add' := fun _ _ => rfl
  }
  continuous := continuous_pi fun i => (AddCircle.continuous_mk' _).comp (continuous_apply i)
  e := OpenPartialHomeomorph.pi fun _ : ι => AddCircle.openPartialHomeomorphCoe (1 : ℝ) (-1/2)
  source := by
    intro i _
    change (0 : ℝ) ∈ Ioo (-1/2) (-1/2+1)
    constructor <;> norm_num
  agree := rfl

noncomputable def LocalChart.withDiscrete (L : LocalChart A ι)
    (D : Type) [TopologicalSpace D] [AddCommGroup D] [DiscreteTopology D] :
    LocalChart (A × D) ι := by
  let j := fun a : A => (a,(0 : D))
  have hj : IsOpenEmbedding j := by
    refine ⟨isEmbedding_prodMkLeft _,?_⟩
    have he : range j = (univ : Set A) ×ˢ {(0 : D)} := by
      ext x
      exact ⟨by rintro ⟨a,rfl⟩; exact ⟨trivial,rfl⟩,
        fun h => ⟨x.1,Prod.ext rfl (Eq.symm h.2)⟩⟩
    rw [he]
    exact isOpen_univ.prod (isOpen_discrete _)
  let k := hj.toOpenPartialHomeomorph j
  refine ⟨L.q.prod 0,L.continuous.prodMk continuous_const,L.e.trans k,⟨L.source,?_⟩,?_⟩
  · exact mem_univ _
  · funext x
    change j (L.q x) = k (L.e x)
    rw [show L.q x = L.e x from congrFun L.agree x]
    rfl

omit [TopologicalSpace A] in
theorem alternating_map {D : Type} [AddCommGroup D] (h : D →+ A)
    (f : X → D) (v : V d X) : h (alternating d f v) = alternating d (h ∘ f) v := by
  induction d with
  | zero => rfl
  | succ d ih => rw [alternating,map_sub,ih,ih,alternating]

theorem alternating_apply (f : X → ι → ℝ) (v : V d X) (i : ι) :
    alternating d f v i = alternating d (fun x => f x i) v := by
  induction d with
  | zero => rfl
  | succ d ih => rw [alternating,Pi.sub_apply,ih,ih,alternating]

variable [TopologicalSpace X] {T : X ≃ₜ X}

/-- Concatenation on orbit cubes, in any direction. -/
def Cocycle (T : X ≃ₜ X) (ρ : V d X → A) : Prop :=
  ∀ (w : Fin d → ℤ) (i : Fin d) (m n : ℤ) (x : X),
    ρ (face T (update w i (m+n)) (fun _ => x)) =
      ρ (face T (update w i m) (fun _ => x)) +
      ρ (face T (update w i n) (fun _ => (T ^ m) x))

variable [Fintype ι]

private theorem small_logarithm (L : LocalChart A ι) (U : Set A) (hU : U ∈ 𝓝 0) (d : ℕ) :
    ∃ B : ℝ, 0 < B ∧ (∀ v, ‖v‖ ≤ 2 ^ d * B → L.q v ∈ U) ∧
      ∃ W ∈ 𝓝 (0 : A), ContinuousOn L.e.symm W ∧
        (∀ a ∈ W, ‖L.e.symm a‖ ≤ B ∧ L.q (L.e.symm a) = a) ∧
        ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, a = b + c →
          L.e.symm a = L.e.symm b + L.e.symm c := by
  have hq : L.q ⁻¹' U ∈ 𝓝 0 := L.continuous.continuousAt.preimage_mem_nhds (by simpa)
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp (inter_mem hq (L.e.open_source.mem_nhds L.source))
  let B := r / (2 ^ d + 3)
  have hB : 0 < B := by dsimp [B]; positivity
  have hB' : (2 ^ d + 3) * B = r := mul_div_cancel₀ _ (by positivity)
  have hr' : 2 * B < r := by nlinarith [show 0 ≤ 2 ^ d * B by positivity]
  have hr'' : 2 ^ d * B < r := by linarith
  refine ⟨B,hB,fun v hv => (hrU (by simpa [Metric.mem_ball] using hv.trans_lt hr'')).1,?_⟩
  have hzero : L.e 0 = 0 := (congrFun L.agree _).symm.trans L.q.map_zero
  have hzero' : L.e.symm 0 = 0 := by rw [← hzero]; exact L.e.left_inv L.source
  have ht : 0 ∈ L.e.target := hzero ▸ L.e.map_source L.source
  have hl : L.e.symm ⁻¹' Metric.ball 0 B ∈ 𝓝 0 :=
    (L.e.continuousAt_symm ht).preimage_mem_nhds (by rw [hzero']; exact Metric.ball_mem_nhds _ hB)
  let W := L.e.target ∩ L.e.symm ⁻¹' Metric.ball 0 B
  have hb (a) (ha : a ∈ W) : ‖L.e.symm a‖ ≤ B :=
    by simpa [Metric.mem_ball] using (Metric.mem_ball.mp ha.2).le
  have he (a) (ha : a ∈ W) : L.q (L.e.symm a) = a :=
    (congrFun L.agree _).trans (L.e.right_inv ha.1)
  refine ⟨W,inter_mem (L.e.open_target.mem_nhds ht) hl,
    L.e.continuousOn_symm.mono inter_subset_left,fun a ha => ⟨hb a ha,he a ha⟩,?_⟩
  intro a ha b hb' c hc h
  apply L.e.injOn (L.e.map_target ha.1)
  · apply (hrU _).2
    rw [Metric.mem_ball,dist_zero_right]
    exact (norm_add_le _ _).trans_lt ((add_le_add (hb b hb') (hb c hc)).trans_lt (by linarith))
  · rw [← L.agree,map_add,he a ha,he b hb',he c hc,h]


/-- Small continuous cocycles are coboundaries with a continuous transfer
in any prescribed neighborhood of zero. The neighborhood W is uniform
over compact minimal systems. -/
theorem small_cocycle (L : LocalChart A ι) (U : Set A) (hU : U ∈ 𝓝 0) (d : ℕ) :
    ∃ W ∈ 𝓝 (0 : A), ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
      [Nonempty Y] {R : Y ≃ₜ Y}, ForwardMinimal R →
      ∀ ρ : V d Y → A, ContinuousOn ρ (Q R (Fin d)) → Cocycle R ρ →
        MapsTo ρ (Q R (Fin d)) W →
      ∃ f : Y → A, Continuous f ∧ (∀ y, f y ∈ U) ∧
        ∀ v ∈ Q R (Fin d), ρ v = alternating d f v := by
  obtain ⟨B,hB,hBU,W,hW,hc,hb,hadd⟩ := small_logarithm L U hU d
  refine ⟨W,hW,?_⟩
  intro Y _ _ _ _ R hm ρ hρ ha hsmall
  let a := L.e.symm ∘ ρ
  have hcont : ContinuousOn a (Q R (Fin d)) := hc.comp hρ hsmall
  have hQ (w : Fin d → ℤ) (x : Y) : face R w (fun _ => x) ∈ Q R (Fin d) :=
    subset_closure ⟨w,x,rfl⟩
  have htransfer (i : ι) :
      ∃ f : Y → ℝ, Continuous f ∧ (∀ y, |f y| ≤ 2 ^ d * B) ∧
        ∀ v ∈ Q R (Fin d), a v i = alternating d f v := by
    refine cube_transfer hm (fun v => a v i) ((continuous_apply i).comp_continuousOn hcont)
      ?_ B ?_
    · intro w j m n x
      exact congrFun (hadd _ (hsmall (hQ _ _)) _ (hsmall (hQ _ _)) _ (hsmall (hQ _ _))
        (ha w j m n x)) i
    · intro v hv
      rw [← Real.norm_eq_abs]
      exact (pi_norm_le_iff_of_nonneg hB.le).mp (hb _ (hsmall hv)).1 i
  choose f hf hfb hfa using htransfer
  let g := fun y i => f i y
  refine ⟨L.q ∘ g,L.continuous.comp (continuous_pi hf),?_,?_⟩
  · intro y
    exact hBU _ ((pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 ^ d * B)).mpr
      (fun i => by simpa using hfb i y))
  · intro v hv
    have he : a v = alternating d g v := by
      funext i
      rw [alternating_apply,hfa i v hv]
    rw [← alternating_map,← he]
    exact (hb _ (hsmall hv)).2.symm

end NilBohr.HKM
