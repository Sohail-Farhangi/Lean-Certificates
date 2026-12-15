module

public import NilBohr.HKMDiscrepancy
public import Mathlib.Topology.CompactOpen

/-!
# Correction of nearly trivial lifts

For a lift φ of a translation on the factor of one lower order, its
discrepancy on (v,φ∘v) is a cocycle. Hence a sufficiently small lift
may be corrected by a small vertical map. When φ commutes with the
structure group the correction is constant along its orbits.
-/

@[expose] public section

namespace NilBohr.HKM

open Set Function FiberRecurrence Face Topology

variable {X : Type} [TopologicalSpace X] {d : ℕ} {T : X ≃ₜ X}

def graphCube (φ : X → X) (v : V d X) : V (d+1) X := stack v (φ ∘ v)

theorem graphCube_cont {φ : X → X} (hc : Continuous φ) :
    Continuous (graphCube (d := d) φ) :=
  stack_cont.comp (continuous_id.prodMk (continuous_pi fun _ => hc.comp (continuous_apply _)))

/-- The short test for a translation of height one. -/
def ShortTest (T : X ≃ₜ X) (d : ℕ) (φ : X → X) : Prop :=
  ∀ v ∈ Q T (Fin d), Adjacent T v (φ ∘ v)

omit [TopologicalSpace X] in
theorem graphCube_glue (φ : X → X) (i : Fin d) {u w z : V d X}
    (hl : ∀ s, i ∉ s → z s = u s)
    (hr : ∀ s, i ∈ s → z s = w s)
    (hm : ∀ s, i ∉ s → u (insert i s) = w s) :
    (∀ s, i.succ ∉ s → graphCube φ z s = graphCube φ u s) ∧
    (∀ s, i.succ ∈ s → graphCube φ z s = graphCube φ w s) ∧
    (∀ s, i.succ ∉ s → graphCube φ u (insert i.succ s) = graphCube φ w s) := by
  refine ⟨?_,?_,?_⟩
  · intro s hs
    have h : i ∉ tailSet s := by simp [tailSet,hs]
    simp [graphCube,stack,hl _ h]
  · intro s hs
    have h : i ∈ tailSet s := by simp [tailSet,hs]
    simp [graphCube,stack,hr _ h]
  · intro s hs
    have h : i ∉ tailSet s := by simp [tailSet,hs]
    have he : tailSet (insert i.succ s) = insert i (tailSet s) := by
      ext j
      simp [tailSet]
    simp [graphCube,stack,he,hm _ h,(Fin.succ_ne_zero i).symm]

theorem orbit_glue (w : Fin d → ℤ) (i : Fin d) (m n : ℤ) (x : X) :
    let u := face T (update w i m) (fun _ => x)
    let v := face T (update w i n) (fun _ => (T ^ m) x)
    let z := face T (update w i (m+n)) (fun _ => x)
    (∀ s, i ∉ s → z s = u s) ∧ (∀ s, i ∈ s → z s = v s) ∧
      (∀ s, i ∉ s → u (insert i s) = v s) := by
  have he (s : Vertex d) (hs : i ∉ s) (r : ℤ) :
      (∑ j ∈ s, update w i r j) = ∑ j ∈ s, w j := by
    exact Finset.sum_congr rfl fun j hj => update_of_ne (by rintro rfl; contradiction) _ _
  refine ⟨?_,?_,?_⟩
  · intro s hs
    change (T ^ (∑ j ∈ s, update w i (m+n) j)) x = (T ^ (∑ j ∈ s, update w i m j)) x
    rw [he s hs,he s hs]
  · intro s hs
    change (T ^ (∑ j ∈ s, update w i (m+n) j)) x = (T ^ (∑ j ∈ s, update w i n j)) ((T ^ m) x)
    rw [zpow_zpow_apply,← Finset.add_sum_erase s _ hs,← Finset.add_sum_erase s (update w i n) hs,
      update_self,update_self,he _ (Finset.notMem_erase _ _),he _ (Finset.notMem_erase _ _)]
    congr 2
    omega
  · intro s hs
    change (T ^ (∑ j ∈ insert i s, update w i m j)) x = (T ^ (∑ j ∈ s, update w i n j)) ((T ^ m) x)
    rw [zpow_zpow_apply,Finset.sum_insert hs,update_self,he s hs,he s hs,add_comm]

variable [CompactSpace X] [T2Space X] [Nonempty X] {H : FiniteOrder T d} {φ : X → X}

/-- A lift satisfies the short test modulo the vertical group. -/
def IsLift (H : FiniteOrder T d) (φ : X → X) : Prop :=
  ∀ v ∈ Q T (Fin d), ∃ a, Repairs H (graphCube φ v) a

noncomputable def defect (H : FiniteOrder T d) (φ : X → X) : V d X → FiberGroup H :=
  discrepancy H ∘ graphCube φ

theorem IsLift.cont (hl : IsLift H φ) (hc : Continuous φ) :
    ContinuousOn (defect H φ) (Q T (Fin d)) :=
  (discrepancy_cont H).comp (graphCube_cont hc).continuousOn (fun v hv => hl v hv)

theorem IsLift.cocycle (hl : IsLift H φ) : Cocycle T (defect H φ) := by
  intro w i m n x
  have hQ (w : Fin d → ℤ) (x : X) : face T w (fun _ => x) ∈ Q T (Fin d) :=
    subset_closure ⟨w,x,rfl⟩
  obtain ⟨h₁,h₂,h₃⟩ := orbit_glue (T := T) w i m n x
  obtain ⟨l,r,h⟩ := graphCube_glue φ i h₁ h₂ h₃
  exact (discrepancy_spec (hl _ (hQ _ _))).unique
    (Repairs.concatenate i.succ (discrepancy_spec (hl _ (hQ _ _)))
      (discrepancy_spec (hl _ (hQ _ _))) l r h)

def correct (φ : X → X) (f : X → FiberGroup H) : X → X :=
  fun x => act (f x) (φ x)

theorem corrected_test (hl : IsLift H φ) {f : X → FiberGroup H}
    (he : ∀ v ∈ Q T (Fin d), defect H φ v = alternating d f v) :
    ShortTest T d (correct φ f) := by
  intro v hv
  have h := (discrepancy_spec (hl v hv)).adjust (stack 0 (f ∘ v))
  change Repairs H (modify _ (stack v (φ ∘ v))) (defect H φ v - _) at h
  rw [modify_stack,modify_zero,signed_stack,signed_zero,sub_zero,signed_comp,he v hv,sub_self] at h
  exact (adjacent_iff _ _ _).mpr (h.eq_zero.mp rfl)

theorem correction_exists {ι : Type} [Fintype ι] (L : LocalChart (FiberGroup H) ι)
    (U : Set (FiberGroup H)) (hU : U ∈ 𝓝 0) :
    ∃ W ∈ 𝓝 (0 : FiberGroup H), ∀ φ : X → X, Continuous φ → IsLift H φ →
      MapsTo (defect H φ) (Q T (Fin d)) W →
      ∃ f : X → FiberGroup H, Continuous f ∧ (∀ x, f x ∈ U) ∧ ShortTest T d (correct φ f) := by
  obtain ⟨W,hW,h⟩ := small_cocycle L U hU d
  refine ⟨W,hW,?_⟩
  intro φ hc hl hs
  obtain ⟨f,hf,hb,he⟩ := h H.minimal _ (hl.cont hc) hl.cocycle hs
  exact ⟨f,hf,hb,corrected_test hl he⟩


omit [Nonempty X] in
/-- A short translation commutes with the top structure group. -/
theorem ShortTest.vertical (ht : ShortTest T d φ) (a : FiberGroup H) (x : X) :
    φ (act a x) = act a (φ x) := by
  have h := ht (tip d x (act a x)) ((tip_iff _ _ _).mpr (a.toMul.same x))
  have he : φ ∘ tip d x (act a x) = tip d (φ x) (φ (act a x)) := by
    funext s
    by_cases hs : s = Finset.univ <;> simp [tip,hs]
  rw [he] at h
  exact ((Vertical.graph_iff x (φ x) _ a.toMul).mpr h).symm

theorem constant_on_fibers {f : X → FiberGroup H} (ht : ShortTest T d (correct φ f))
    (hφ : ∀ a : FiberGroup H, ∀ x, φ (act a x) = act a (φ x))
    {x y : X} (hr : Face.Rel T d y x) : f y = f x := by
  let a := Additive.ofMul (Vertical.move H hr)
  have he : act a x = y := Vertical.move_self H hr
  have h := ht.vertical a x
  rw [he] at h
  have hy : φ y = act a (φ x) := he ▸ hφ a x
  unfold correct at h
  rw [hy,← act_add,← act_add,add_comm a] at h
  exact add_right_cancel (act_free h)

theorem small_defect (H : FiniteOrder T d) (W : Set (FiberGroup H)) (hW : W ∈ 𝓝 0) :
    ∃ V ∈ 𝓝 (ContinuousMap.id X), ∀ φ ∈ V, IsLift H φ → MapsTo (defect H φ) (Q T (Fin d)) W := by
  obtain ⟨W',hsub,ho,h0⟩ := mem_nhds_iff.mp hW
  let D := V d X × FiberGroup H
  let E := C(X,X) × D
  let g := fun p : E => (graphCube p.1 p.2.1,p.2.2)
  have hval : Continuous (fun p : E => p.2.1) := continuous_fst.comp continuous_snd
  have hcoeff : Continuous (fun p : E => p.2.2) := continuous_snd.comp continuous_snd
  have hgraph : Continuous (fun p : E => p.1 ∘ p.2.1) := by
    apply continuous_pi
    intro s
    exact continuous_eval.comp (show Continuous (fun p : E => (p.1,p.2.1 s)) from
      continuous_fst.prodMk ((continuous_apply s).comp hval))
  have hg : Continuous g := (stack_cont.comp (hval.prodMk hgraph)).prodMk hcoeff
  let bad := {p : E | p.2.1 ∈ Q T (Fin d) ∧ Repairs H (graphCube p.1 p.2.1) p.2.2 ∧ p.2.2 ∉ W'}
  have hbad : IsClosed bad :=
    (isClosed_closure.preimage hval).inter (((repairs_closed H).preimage hg).inter
      (ho.isClosed_compl.preimage hcoeff))
  have hgood : ContinuousMap.id X ∉ Prod.fst '' bad := by
    rintro ⟨⟨ψ,v,a⟩,⟨hv,ha,hnot⟩,he⟩
    change ψ = _ at he
    subst ψ
    have he : a = 0 := ha.eq_zero.mpr (duplicate T hv)
    exact hnot (he.symm ▸ h0)
  refine ⟨_,(isClosedMap_fst_of_compactSpace _ hbad).isOpen_compl.mem_nhds hgood,?_⟩
  intro ψ hψ hl v hv
  apply hsub
  by_contra h
  exact hψ ⟨(ψ,v,defect H ψ v),⟨hv,discrepancy_spec (hl v hv),h⟩,rfl⟩

/-- Every sufficiently small continuous lift can be repaired by a small
fiberwise translation. The result is a translation in the short test. -/
theorem correct_lift {ι : Type} [Fintype ι] (L : LocalChart (FiberGroup H) ι)
    (U : Set (FiberGroup H)) (hU : U ∈ 𝓝 0) :
    ∃ V ∈ 𝓝 (ContinuousMap.id X), ∀ φ ∈ V, IsLift H φ →
      ∃ f : X → FiberGroup H, Continuous f ∧ (∀ x, f x ∈ U) ∧
        Continuous (correct φ f) ∧ ShortTest T d (correct φ f) := by
  obtain ⟨W,hW,h⟩ := correction_exists L U hU
  obtain ⟨D,hD,hs⟩ := small_defect H W hW
  refine ⟨D,hD,?_⟩
  intro ψ hψ hl
  obtain ⟨f,hf,hb,ht⟩ := h ψ ψ.continuous hl (hs ψ hψ hl)
  exact ⟨f,hf,hb,act_cont.comp (hf.prodMk ψ.continuous),ht⟩

end NilBohr.HKM
