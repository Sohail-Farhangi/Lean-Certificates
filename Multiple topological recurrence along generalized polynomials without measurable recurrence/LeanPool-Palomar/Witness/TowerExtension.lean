module
public import Witness.TowerAction
/-! The label cocycle over the rearranged base. -/
@[expose] public section
noncomputable section
namespace Witness.Tower.Plan
open Filter MeasureTheory Finset
open scoped Classical
variable {X : Type*} [MeasurableSpace X] {C : Clock X} (B : Plan C) (T : ℕ → Tile)

def delta (n : ZZ) (x : X) (j : ℕ) :=
  C.label T j (B.base.act n x) - C.label T j x

def coc (n : ZZ) (x : X) : ZMod 2 :=
  if ∀ᶠ j in atTop, B.delta T n x j = 1 then 1 else 0

theorem coc_meas (n : ZZ) : Measurable (B.coc T n) := by
  apply Measurable.ite _ measurable_const measurable_const
  have eq : {x | ∀ᶠ j in atTop, B.delta T n x j = 1} =
      ⋃ k : ℕ, ⋂ j ≥ k, {x | B.delta T n x j = 1} := by
    ext; simp [eventually_atTop]
  rw [eq]
  refine MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_eq_fun ?_ measurable_const
  exact ((C.label_meas T j).comp (B.base.preserves n).measurable).sub (C.label_meas T j)

theorem stabilized {n : ZZ} {x : X} {j : ℕ}
    (h : ∀ i ≥ j, C.digit i (B.base.act n x) = C.digit i x) :
    ∀ᶠ k in atTop, B.delta T n x k = B.delta T n x j := by
  filter_upwards [eventually_ge_atTop j] with k hk
  unfold delta Clock.label
  rw [← sum_sub_distrib,← sum_sub_distrib]
  symm
  refine sum_subset (range_mono hk) (fun i _ hi => ?_)
  simp only [Clock.word,h i (show j ≤ i by simpa using hi),sub_self]

theorem coc_of_eventually {n : ZZ} {x : X} {a : ZMod 2}
    (h : ∀ᶠ k in atTop, B.delta T n x k = a) : B.coc T n x = a := by
  unfold coc
  split
  next h1 => exact (h1.and h).exists.choose_spec.1.symm.trans (h1.and h).exists.choose_spec.2
  next h1 =>
    have hn : a ≠ 1 := fun e => h1 (h.mono fun _ hm => hm.trans e)
    exact (show ∀ a : ZMod 2, a ≠ 1 → 0 = a by decide) _ hn

theorem eventual_coc (n : ZZ) (x : X) :
    ∀ᶠ k in atTop, B.delta T n x k = B.coc T n x := by
  have h := B.realizes n x
  unfold Motion at h
  split at h
  · obtain ⟨j,hj⟩ := h.exists
    have he := B.stabilized T (n := n) (x := x) (j := j) fun _ hk => hj.digit hk
    rw [B.coc_of_eventually T he]
    exact he
  · have he : B.base.act n x = x := by
      change C.R.act (B.shiftBy n x) x = x
      rw [h,C.R.act_one]; rfl
    simp [coc,delta,he]
    exact ⟨0,fun _ _ x => ⟨x,le_rfl⟩⟩

theorem coc_mul (n m : ZZ) (x : X) :
    B.coc T (n*m) x = B.coc T n (B.base.act m x) + B.coc T m x := by
  obtain ⟨j,hu,hv,hw⟩ := ((B.eventual_coc T (n*m) x).and
    ((B.eventual_coc T n (B.base.act m x)).and (B.eventual_coc T m x))).exists
  rw [← hu,← hv,← hw]
  unfold delta
  rw [B.base.act_mul,Function.comp_apply]
  abel

def system : Dyn (X × ZMod 2) where
  measure := C.R.measure.prod coin
  probability := inferInstance
  act n p := (B.base.act n p.1,B.coc T n p.1 + p.2)
  act_one := by
    funext p
    have h : B.coc T 1 p.1 = 0 := B.coc_of_eventually T
      (.of_forall fun _ => by simp [delta,B.base.act_one])
    simp [h,B.base.act_one]
  act_mul n m := by
    funext p
    simp only [Function.comp_apply,B.base.act_mul,B.coc_mul,add_assoc]
  preserves n := (B.base.preserves n).skew_product (g := fun x a => B.coc T n x + a)
    (((B.coc_meas T n).comp measurable_fst).add measurable_snd)
    (.of_forall fun x => (measurePreserving_add_left coin (B.coc T n x)).map_eq)

theorem swap_commutes : Function.Commute ((B.system T).act step) swap := by
  intro p
  change (B.base.act step p.1, B.coc T step p.1 + (1+p.2)) = (B.base.act step p.1, 1+(B.coc T step p.1 + p.2))
  rw [add_left_comm]
end Witness.Tower.Plan
