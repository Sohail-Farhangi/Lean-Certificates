module

public import NilBohr.HKMGluing
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Transport between fibers of the highest-order projection

A pair in a fiber determines a unique vertical motion through every
point by completing one cube. Continuity follows from compactness
and uniqueness. Since the system is minimal, commuting with T then
determines the motion from one of its values.
-/

@[expose] public section

namespace NilBohr.HKM

open Set Function FiberRecurrence Face

variable {X : Type} {d : ℕ}

/-- A single exception at the top vertex. -/
def tip (d : ℕ) (x y : X) : V d X :=
  fun s => if s = Finset.univ then y else x

def tailSet (s : Vertex (d+1)) : Vertex d :=
  Finset.univ.filter (fun i : Fin d => i.succ ∈ s)

theorem tailSet_lo (s : Vertex d) : tailSet (s.map (Fin.succEmb d)) = s := by
  ext i
  simp [tailSet]

theorem tailSet_hi (s : Vertex d) : tailSet (insert 0 (s.map (Fin.succEmb d))) = s := by
  ext i
  simp [tailSet]

def stack (a b : V d X) : V (d+1) X :=
  fun s => if 0 ∈ s then b (tailSet s) else a (tailSet s)

theorem layers_stack (a b : V d X) : layers (stack a b) = (a,b) := by
  apply Prod.ext <;> funext s <;>
    simp [layers, lo, hi, stack, tailSet_lo, tailSet_hi]

theorem stack_layers (v : V (d+1) X) : stack (lo v) (hi v) = v :=
  layers_injective (layers_stack _ _)

theorem eq_top (s : Vertex (d+1)) :
    s = Finset.univ ↔ 0 ∈ s ∧ tailSet s = Finset.univ := by
  constructor
  · rintro rfl
    simp [tailSet]
  · rintro ⟨h0,he⟩
    apply Finset.eq_univ_of_forall
    intro i
    cases i using Fin.cases with
    | zero => exact h0
    | succ j =>
      have h : j ∈ tailSet s := he.symm ▸ Finset.mem_univ _
      exact (Finset.mem_filter.mp h).2

variable [TopologicalSpace X]

theorem adjacent_iff (T : X ≃ₜ X) (a b : V d X) :
    Adjacent T a b ↔ stack a b ∈ Q T (Fin (d+1)) := by
  constructor
  · rintro ⟨v,hv,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rwa [stack_layers]
  · intro h
    exact ⟨_,h,layers_stack a b⟩

theorem tip_iff (T : X ≃ₜ X) (x y : X) :
    tip d x y ∈ Q T (Fin d) ↔ Face.Rel T d y x := by
  have he : (fun s : Vertex d => tip d x y sᶜ) = cut d y x := by
    funext s
    simp [tip,cut]
  have he' : (fun s : Vertex d => cut d y x sᶜ) = tip d x y := by
    funext s
    simp [tip,cut]
  unfold Face.Rel
  exact ⟨fun h => he ▸ reflect_Q T _ h, fun h => he' ▸ reflect_Q T _ h⟩

theorem duplicate (T : X ≃ₜ X) {a : V d X} (ha : a ∈ Q T (Fin d)) :
    stack a a ∈ Q T (Fin (d+1)) :=
  (adjacent_iff _ _ _).mp (adjacent_self ha)

theorem two_colors (T : X ≃ₜ X) (hm : ForwardMinimal T) (x z : X) :
    (fun s : Vertex (d+1) => if 0 ∈ s then z else x) ∈ Q T (Fin (d+1)) := by
  let f := fun s : Vertex (d+1) => if 0 ∈ s then (Finset.univ : Vertex 1) else ∅
  have hf : CubeMap f := by
    intro w
    refine ⟨0,fun i => if 0 = i then (∑ j,w j) else 0,?_⟩
    intro s
    by_cases h : 0 ∈ s <;> simp [h,f]
  let v := fun s : Vertex 1 => if (0 : Fin 1) ∈ s then z else x
  have he : v ∘ f = fun s => if 0 ∈ s then z else x := by
    funext s
    by_cases h : 0 ∈ s <;> simp [v,f,h]
  exact he ▸ map_cube T hf (all_edges T hm v)

theorem tip_corner {T : X ≃ₜ X} (hm : ForwardMinimal T) {x y : X}
    (h : Face.Rel T d y x) (z : X) : Corner T (stack (tip d x y) (tip d z z)) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    have he : eraseFace 0 (stack (tip d x y) (tip d z z)) = stack (tip d x y) (tip d x y) := by
      funext s
      have htail : tailSet (s.erase 0) = tailSet s := by
        ext j
        simp [tailSet]
      simp [eraseFace,stack,htail]
    rw [he]
    exact duplicate T ((tip_iff T x y).mpr h)
  | succ j =>
    have he : eraseFace j.succ (stack (tip d x y) (tip d z z)) =
        fun s => if 0 ∈ s then z else x := by
      funext s
      have ht : tailSet (s.erase j.succ) ≠ Finset.univ := by
        intro he
        have hh : j ∈ tailSet (s.erase j.succ) := he.symm ▸ Finset.mem_univ _
        simp [tailSet] at hh
      simp [eraseFace,stack,tip,ht,(Fin.succ_ne_zero j).symm]
    rw [he]
    exact two_colors T hm _ _

/-- A pair of tips on opposite faces of a (d+1)-cube. -/
def Parallel (T : X ≃ₜ X) (d : ℕ) (x y z w : X) : Prop :=
  Adjacent T (tip d x y) (tip d z w)

omit [TopologicalSpace X] in
theorem stack_agree (x y z w u : X) :
    upToTop (stack (tip d x y) (tip d z w)) (stack (tip d x y) (tip d z u)) := by
  intro s hs
  by_cases h0 : 0 ∈ s
  · have htail : tailSet s ≠ Finset.univ := fun he => hs ((eq_top s).mpr ⟨h0,he⟩)
    simp [stack,tip,h0,htail]
  · simp [stack,h0]

variable [CompactSpace X] [T2Space X] {T : X ≃ₜ X}

theorem parallel_exists_unique (hm : ForwardMinimal T)
    (h : ∀ x y, Face.Rel T (d+1) x y → x = y)
    {x y : X} (hr : Face.Rel T d y x) (z : X) :
    ∃! w, Parallel T d x y z w := by
  obtain ⟨v,hv,he⟩ := complete hm (distal_of_order h) _ (tip_corner hm hr z)
  let w := v Finset.univ
  have heq : stack (tip d x y) (tip d z w) = v := by
    funext s
    by_cases ht : s = Finset.univ
    · subst s
      have hh : tailSet (Finset.univ : Vertex (d+1)) = Finset.univ :=
        ((eq_top _).mp rfl).2
      simp [stack,w,tip,hh]
    · exact (stack_agree x y z w z s ht).trans (he s ht)
  refine ⟨w,(adjacent_iff _ _ _).mpr (heq.symm ▸ hv),?_⟩
  intro u hu
  have hmatch := unique hm h _ _ ((adjacent_iff _ _ _).mp hu)
    ((adjacent_iff _ _ _).mp (show Parallel T d x y z w from (adjacent_iff _ _ _).mpr
      (heq.symm ▸ hv))) (stack_agree x y z u w)
  have hh : tailSet (Finset.univ : Vertex (d+1)) = Finset.univ := ((eq_top _).mp rfl).2
  simpa [stack,tip,hh] using congrFun hmatch Finset.univ

/-- We need the value of d only to be positive for the top structure
group to be defined over genuine edges. -/
structure FiniteOrder (T : X ≃ₜ X) (d : ℕ) : Prop where
  minimal : ForwardMinimal T
  order : ∀ x y, Face.Rel T (d+1) x y → x = y
  pos : 0 < d

omit [CompactSpace X] [T2Space X] in
theorem Parallel.right {x y z w : X} (h : Parallel T d x y z w) :
    Face.Rel T d w z := by
  obtain ⟨v,hv,he⟩ := Adjacent.swap h
  have heq : lo v = tip d z w := (Prod.mk.inj he).1
  exact (tip_iff _ _ _).mp (heq ▸ lower_Q T hv)

omit [CompactSpace X] [T2Space X] in
theorem Parallel.translate {x y z w : X} (h : Parallel T d x y z w) (n : ℤ) :
    Parallel T d x y ((T ^ n) z) ((T ^ n) w) := by
  have he := Adjacent.move h 0 0 n
  rw [face_zero,face_zero] at he
  have hh : tip d ((T ^ n) z) ((T ^ n) w) = diag T n (tip d z w) := by
    funext s
    change (if s = Finset.univ then _ else _) =
      (T ^ n) (if s = Finset.univ then _ else _)
    split <;> rfl
  unfold Parallel
  rw [hh]
  exact he

theorem parallel_closed (T : X ≃ₜ X) (d : ℕ) :
    IsClosed {p : (X × X) × X × X | Parallel T d p.1.1 p.1.2 p.2.1 p.2.2} := by
  have hc : Continuous (fun z : X × X => tip d z.1 z.2) := by
    apply continuous_pi
    intro s
    by_cases hs : s = Finset.univ
    · simp only [tip, hs, ↓reduceIte]
      exact continuous_snd
    · simp only [tip, hs, ↓reduceIte]
      exact continuous_fst
  exact (adjacent_closed T).preimage ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))

namespace FiniteOrder

variable (H : FiniteOrder T d)

noncomputable def motion {x y : X} (h : Face.Rel T d y x) : X → X :=
  fun z => Classical.choose (parallel_exists_unique H.minimal H.order h z)

theorem parallel {x y : X} (h : Face.Rel T d y x) (z : X) :
    Parallel T d x y z (H.motion h z) :=
  (Classical.choose_spec (parallel_exists_unique H.minimal H.order h z)).1

theorem motion_eq {x y : X} (h : Face.Rel T d y x) {z w : X} (hp : Parallel T d x y z w) :
    H.motion h z = w :=
  ((Classical.choose_spec (parallel_exists_unique H.minimal H.order h z)).2 w hp).symm

theorem motion_self {x y : X} (h : Face.Rel T d y x) : H.motion h x = y :=
  H.motion_eq h (adjacent_self ((tip_iff _ _ _).mpr h))

theorem motion_translate {x y : X} (h : Face.Rel T d y x) (k : ℤ) (z : X) :
    H.motion h ((T ^ k) z) = (T ^ k) (H.motion h z) :=
  H.motion_eq h ((H.parallel h z).translate k)

theorem motion_cont {x y : X} (h : Face.Rel T d y x) : Continuous (H.motion h) := by
  apply continuous_of_isClosed_graph
  have he : (H.motion h).graph =
      {p : X × X | Parallel T d x y p.1 p.2} := by
    ext p
    constructor
    · intro hp
      change H.motion h p.1 = p.2 at hp
      change Parallel T d x y p.1 p.2
      rw [← hp]
      exact H.parallel h _
    · intro hp
      exact H.motion_eq h hp
  rw [he]
  exact (parallel_closed T d).preimage (show Continuous (fun p : X × X => ((x,y),p))
    from continuous_const.prodMk continuous_id)

theorem motion_origin {x y : X} (h : Face.Rel T d y x) (z : X) :
    H.motion (H.parallel h z).right = H.motion h := by
  funext w
  apply H.motion_eq
  exact Adjacent.glue H.minimal (distal_of_order H.order)
    (Adjacent.swap (H.parallel h z)) (H.parallel h w)

end FiniteOrder

end NilBohr.HKM
