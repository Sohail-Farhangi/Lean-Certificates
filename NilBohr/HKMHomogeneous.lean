module

public import NilBohr.HKMTower
public import NilBohr.HKMExtension
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Homogeneity of a finite Lie tower

Open projection gives local transitivity by induction on the tower.
Local rigidity in the kernel gives discrete stabilizers by the same
induction. Minimality promotes local transitivity to transitivity.
-/

@[expose] public section

namespace NilBohr.HKM

open Set Function FiberRecurrence Face Topology Filter TopologicalSpace Motions

section

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [Nonempty Y]
    {d m : ℕ} {T : X ≃ₜ X} {H : FiniteOrder T d} {R : Y ≃ₜ Y} {π : X → Y}

structure LocalMotion (H : FiniteOrder T d) : Prop where
  discrete : ∀ x : X, ∀ᶠ g in 𝓝 (1 : Motions H), g x = x → g = 1
  open_at : ∀ x : X, ∀ U ∈ 𝓝 (1 : Motions H), (fun g : Motions H => g x) '' U ∈ 𝓝 x

namespace Motions

omit [Nonempty X] in
theorem all_vertical (H : FiniteOrder T d) (hd : d = 1) (x y : X) :
    ∃ a : FiberGroup H, act a x = y := by
  have h : Face.Rel T d y x := by
    rw [hd]
    exact all_edges T H.minimal _
  exact ⟨Additive.ofMul (Vertical.move H h),Vertical.move_self H h⟩

omit [Nonempty X] in
theorem vertical_unique (g : Motions H) {x y : X} (hx : g x = x)
    (hy : ∃ a : FiberGroup H, act a x = y) : g y = y := by
  obtain ⟨a,rfl⟩ := hy
  rw [g.test.vertical,hx]

theorem base_central (H : FiniteOrder T d) (hd : d = 1) : Surjective (central H) := by
  intro g
  let x := Classical.arbitrary X
  obtain ⟨a,ha⟩ := all_vertical H hd x (g x)
  refine ⟨Multiplicative.ofAdd a,?_⟩
  let b := central H (Multiplicative.ofAdd a)
  have he : ∀ y, (g⁻¹*b) y = y := fun y =>
    vertical_unique _ (x := x) (by rw [Motions.mul_apply,show b x = g x from ha]; simp)
      (all_vertical H hd x y)
  exact (inv_mul_eq_one.mp (Motions.ext he)).symm

theorem one_motion (H : FiniteOrder T d) (hd : d = 1) : LocalMotion H := by
  constructor
  · intro x
    filter_upwards with g hg
    exact Motions.ext fun y => vertical_unique g hg (all_vertical H hd x y)
  · intro x U hU
    have hw : (fun a : FiberGroup H => central H (Multiplicative.ofAdd a)) ⁻¹' U ∈ 𝓝 0 :=
      (central_cont H).continuousAt.preimage_mem_nhds (by change U ∈ 𝓝 (central H 1); rwa [map_one])
    obtain ⟨D,hD,hd',h⟩ := near_diagonal H _ hw
    have he : ∀ᶠ y in 𝓝 x, (x,y) ∈ D :=
      (continuous_const.prodMk continuous_id).continuousAt (hD.mem_nhds (hd' x))
    apply mem_of_superset he
    intro y hy
    obtain ⟨a,ha⟩ := all_vertical H hd x y
    exact ⟨central H (Multiplicative.ofAdd a),h x x a (hd' x) (ha.symm ▸ hy),ha⟩

omit [Nonempty X] in
theorem eval_at (x : X) : Continuous (fun g : Motions H => g x) :=
  eval_cont.comp (continuous_id.prodMk continuous_const)

end Motions


namespace TopFactor

variable (P : TopFactor H R π) {J : FiniteOrder R m}

omit [Nonempty Y] in
include P in
theorem step_motion {ι : Type} [Fintype ι] (L : LocalChart (FiberGroup H) ι)
    (h : LocalMotion J) : LocalMotion H := by
  constructor
  · intro x
    have ht : Tendsto (P.project J) (𝓝 1) (𝓝 1) := by
      simpa using (P.project_cont J).tendsto 1
    filter_upwards [P.project_local J L,ht.eventually (h.discrete (π x))] with g hg hp
    intro hx
    obtain ⟨a,rfl⟩ := hg (hp (by rw [P.project_apply,hx]))
    have ha : a.toAdd = 0 := act_free (b := (0 : FiberGroup H)) hx
    have ha' : a = 1 := congrArg Multiplicative.ofAdd ha
    rw [ha',map_one]
  · intro x U hU
    let j := fun p : FiberGroup H × Motions H => central H (Multiplicative.ofAdd p.1) * p.2
    have hc : Continuous j := ((central_cont H).comp continuous_fst).mul continuous_snd
    have hm : j ⁻¹' U ∈ 𝓝 (0,1) :=
      hc.continuousAt.preimage_mem_nhds (by simpa [j] using hU)
    obtain ⟨W,hW,V,hV,hsub⟩ := mem_nhds_prod_iff.mp hm
    obtain ⟨D,hD,hd,hnear⟩ := near_diagonal H W hW
    obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp (hD.mem_nhds (hd x))
    have hpre : (fun g : Motions H => g x) ⁻¹' A ∈ 𝓝 1 :=
      (eval_at x).continuousAt.preimage_mem_nhds hA
    have him : P.project J '' (V ∩ (fun g : Motions H => g x) ⁻¹' A) ∈ 𝓝 1 := by
      simpa using (P.project_open J L).image_mem_nhds (inter_mem hV hpre)
    have hπ := P.cont.continuousAt.preimage_mem_nhds (h.open_at (π x) _ him)
    apply mem_of_superset (inter_mem hB hπ)
    rintro y ⟨hy,_,⟨g,⟨hg,hx⟩,rfl⟩,he⟩
    obtain ⟨b,hb⟩ := P.fiber (show π y = π (g x) from he.symm.trans (P.project_apply J g x))
    have hW' : b ∈ W := hnear (g x) (g x) b (hd _) (hb.symm ▸
      (show (g x,y) ∈ D from hAB ⟨hx,hy⟩))
    exact ⟨j (b,g),hsub (show (b,g) ∈ W ×ˢ V from ⟨hW',hg⟩),hb⟩

end TopFactor

end


variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
    {d : ℕ} {T : X ≃ₜ X} {H : FiniteOrder T d}

theorem LieTower.local_motion (h : LieTower H) : LocalMotion H := by
  induction h with
  | base _ hd => exact one_motion _ hd
  | step P h _ _ ih =>
    obtain ⟨ι,_,⟨L⟩⟩ := h
    exact P.step_motion L ih

namespace LocalMotion

variable (h : LocalMotion H)

omit [Nonempty X] in
include h in
theorem open_orbit (x : X) : IsOpenMap (fun g : Motions H => g x) := by
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨g,hg,rfl⟩
  have hpre : (fun k : Motions H => k * g) ⁻¹' U ∈ 𝓝 1 :=
    (continuous_id.mul continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using hU.mem_nhds hg)
  apply mem_of_superset (h.open_at (g x) _ hpre)
  rintro _ ⟨k,hk,rfl⟩
  exact ⟨k*g,hk,rfl⟩

omit [Nonempty X] in
include h in
theorem transitive (x : X) : Surjective (fun g : Motions H => g x) := by
  intro y
  have hO := h.open_orbit y univ isOpen_univ
  obtain ⟨n,_,g,_,he⟩ := H.minimal x _ hO ⟨y,1,trivial,rfl⟩
  refine ⟨g⁻¹ * step H n,?_⟩
  change g⁻¹ ((T ^ (n : ℤ)) x) = y
  rw [FiberRecurrence.zpow_iterate,← he]
  exact inv_apply_apply _ _

omit [Nonempty X] in
def stabilizer (H : FiniteOrder T d) (x : X) : Subgroup (Motions H) where
  carrier := {g | g x = x}
  one_mem' := rfl
  mul_mem' := by
    intro g f hg hf
    change g (f x) = x
    rw [show f x = x from hf]
    exact hg
  inv_mem' := by
    intro g hg
    exact (congrArg (fun y => g⁻¹ y) (show g x = x from hg)).symm.trans (inv_apply_apply g x)

omit [Nonempty X] in
include h in
theorem discrete_stabilizer (x : X) : DiscreteTopology (stabilizer H x) := by
  apply discreteTopology_of_isOpen_singleton_one
  apply isOpen_iff_mem_nhds.mpr
  rintro _ (rfl : _ = (1 : stabilizer H x))
  have ht : Tendsto (Subtype.val : stabilizer H x → Motions H) (𝓝 1) (𝓝 1) :=
    continuous_subtype_val.continuousAt
  exact (ht.eventually (h.discrete x)).mono fun g hg => Subtype.ext (hg g.property)

omit [Nonempty X] in
def evaluate (H : FiniteOrder T d) (x : X) : Motions H ⧸ stabilizer H x → X :=
  fun q => Quotient.liftOn' q (fun g : Motions H => g x) (by
    intro g k he
    have he' : g⁻¹ (k x) = x := QuotientGroup.leftRel_apply.mp he
    exact (congrArg (fun y => g y) he').symm.trans (apply_inv_apply g (k x)))

omit [Nonempty X] in
include h in
theorem homeomorphic (x : X) : IsHomeomorph (evaluate H x) := by
  have hq : IsOpenQuotientMap (QuotientGroup.mk : Motions H → Motions H ⧸ stabilizer H x) :=
    QuotientGroup.isOpenQuotientMap_mk
  refine ⟨hq.continuous_comp_iff.mp (eval_at x),hq.isOpenMap_iff.mpr (h.open_orbit x),?_,?_⟩
  · intro a b he
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨k,rfl⟩ := QuotientGroup.mk_surjective b
    apply QuotientGroup.eq.mpr
    change g⁻¹ (k x) = x
    rw [← (show g x = k x from he)]
    exact inv_apply_apply _ _
  · intro y
    obtain ⟨g,hg⟩ := h.transitive x y
    exact ⟨g,hg⟩

end LocalMotion

end NilBohr.HKM
