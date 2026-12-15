module

public import NilBohr.HKMTransport
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# The top structure group

A useful simplification for dynamical cubes is that a continuous map
commuting with T may be applied on one layer alone. This follows by
approximating the value at the base point by iterates, with the other
face parameters fixed. Consequently every vertical motion commutes
with every continuous equivariant map. The top structure group is the
compact abelian group of these motions with pointwise convergence.
-/

@[expose] public section

namespace NilBohr.HKM

open Function Set FiberRecurrence Face

variable {X : Type} [TopologicalSpace X] {T : X ≃ₜ X} {d : ℕ}

theorem map_layer [CompactSpace X] [T2Space X]
    (hm : ForwardMinimal T) (f : X → X) (hc : Continuous f) (he : Semiconj f T T)
    (v : V d X) (hv : v ∈ Q T (Fin d)) : Adjacent T v (f ∘ v) := by
  let g := fun u : V d X => (u, f ∘ u)
  have hg : Continuous g := continuous_id.prodMk
    (continuous_pi fun _ => hc.comp (continuous_apply _))
  refine closure_minimal (t := g ⁻¹' {z | Adjacent T z.1 z.2}) ?_
    ((adjacent_closed T).preimage hg) hv
  rintro _ ⟨w,x,rfl⟩
  let u := face T w (fun _ => x)
  let j := fun y => (u, face T w (fun _ => y))
  have hj : Continuous j := continuous_const.prodMk
    ((face T w).continuous.comp (continuous_pi fun _ => continuous_id))
  have hf : f ∘ u = face T w (fun _ => f x) := funext fun s =>
    semiconj_zpow he (∑ i ∈ s, w i) _
  change Adjacent T u (f ∘ u)
  rw [hf]
  refine minimal_image_subset hm j hj _ (adjacent_closed T) x ?_ (f x)
  intro n
  have had := (adjacent_self (face_Q T w (constant_Q T x))).move 0 0 n
  rw [face_zero,diag_comm T w n] at had
  have hn : diag T n (fun _ : Vertex d => x) = (fun _ => T^[n] x) :=
    funext fun _ => FiberRecurrence.zpow_iterate T n x
  rw [hn] at had
  exact had

variable [CompactSpace X] [T2Space X]

namespace FiniteOrder

variable (H : FiniteOrder T d)

theorem motion_central {x y : X} (h : Face.Rel T d y x)
    (f : X → X) (hc : Continuous f) (he : Semiconj f T T) (z : X) :
    H.motion h (f z) = f (H.motion h z) := by
  have hh := H.parallel h z
  have had := map_layer H.minimal f hc he _
    ((tip_iff _ _ _).mpr (Parallel.right hh))
  have hf : f ∘ tip d z (H.motion h z) = tip d (f z) (f (H.motion h z)) := by
    funext s
    by_cases hs : s = Finset.univ <;> simp [tip,hs]
  rw [hf] at had
  exact H.motion_eq h (Adjacent.glue H.minimal (distal_of_order H.order) hh had)

end FiniteOrder

/-- Continuous self-maps over the order-(d−1) projection commuting
with the transformation. Invertibility will follow from the cube test. -/
structure Vertical (H : FiniteOrder T d) where
  toFun : X → X
  cont : Continuous toFun
  equiv : Semiconj toFun T T
  same : ∀ z, Face.Rel T d (toFun z) z

namespace Vertical

variable {H : FiniteOrder T d}

instance : CoeFun (Vertical H) (fun _ => X → X) := ⟨toFun⟩

omit [CompactSpace X] [T2Space X] in
@[ext] theorem ext {f g : Vertical H} (h : ∀ z, f z = g z) : f = g := by
  cases f
  cases g
  congr
  exact funext h

instance : TopologicalSpace (Vertical H) := TopologicalSpace.induced toFun inferInstance

omit [CompactSpace X] [T2Space X] in
theorem eval_cont (z : X) : Continuous (fun f : Vertical H => f z) :=
  (continuous_apply z).comp (continuous_induced_dom (f := toFun))

instance : T2Space (Vertical H) :=
  (show Topology.IsEmbedding (toFun : Vertical H → X → X) from
    ⟨⟨rfl⟩,fun _ _ he => ext (congrFun he)⟩).t2Space

omit [CompactSpace X] in
theorem eq_at {f g : Vertical H} {z : X} (he : f z = g z) : f = g := by
  apply ext
  refine minimal_image_subset H.minimal id continuous_id {x | f x = g x}
    (isClosed_eq f.cont g.cont) z ?_
  intro n
  change f (T^[n] z) = g (T^[n] z)
  rw [f.equiv.iterate_right,g.equiv.iterate_right,he]

noncomputable def move (H : FiniteOrder T d) {x y : X} (h : Face.Rel T d y x) :
    Vertical H where
  toFun := H.motion h
  cont := H.motion_cont h
  equiv := fun z => by simpa only [zpow_one] using H.motion_translate h 1 z
  same := fun z => (H.parallel h z).right

theorem move_self (H : FiniteOrder T d) {x y : X} (h : Face.Rel T d y x) :
    move H h x = y := H.motion_self h

theorem move_eq (f : Vertical H) (x : X) : move H (f.same x) = f :=
  eq_at (move_self H (f.same x))

theorem central (f : Vertical H) (g : X → X) (hc : Continuous g) (he : Semiconj g T T)
    (z : X) : f (g z) = g (f z) := by
  conv_lhs => rw [← f.move_eq z]
  exact (H.motion_central (f.same z) g hc he z).trans (congrArg g (move_self H (f.same z)))

instance : One (Vertical H) :=
  ⟨⟨id,continuous_id,fun _ => rfl,rel_diag T d⟩⟩

instance : Mul (Vertical H) :=
  ⟨fun f g => ⟨f ∘ g, f.cont.comp g.cont,fun z => by
    change f (g (T z)) = T (f (g z))
    rw [g.equiv,f.equiv],
    fun z => (relation T H.minimal d).trans (f.same (g z)) (g.same z)⟩⟩

variable [Nonempty X]

noncomputable instance : Inv (Vertical H) :=
  ⟨fun f => move H ((f.same (Classical.arbitrary X)).symm H.minimal)⟩

noncomputable instance : CommGroup (Vertical H) where
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun _ => rfl
  mul_one := fun _ => rfl
  mul_comm := fun f g => ext (f.central g g.cont g.equiv)
  inv_mul_cancel := fun f =>
    eq_at (move_self H ((f.same (Classical.arbitrary X)).symm H.minimal))

omit [Nonempty X] in
theorem graph_iff (x z w : X) (f : Vertical H) :
    f z = w ↔ Parallel T d x (f x) z w := by
  have he : H.motion (f.same x) z = f z :=
    congrArg (fun q : Vertical H => q z) (move_eq f x)
  constructor
  · intro hh
    rw [← hh]
    exact he ▸ H.parallel (f.same x) z
  · intro hp
    exact he.symm.trans (H.motion_eq _ hp)

theorem action_cont : Continuous (fun p : Vertical H × X => p.1 p.2) := by
  let x := Classical.arbitrary X
  apply continuous_of_isClosed_graph
  let g := fun p : (Vertical H × X) × X => ((x,p.1.1 x),p.1.2,p.2)
  have hc : Continuous g :=
    (continuous_const.prodMk ((eval_cont _).comp (continuous_fst.comp continuous_fst))).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have he : (fun p : Vertical H × X => p.1 p.2).graph =
      g ⁻¹' {p | Parallel T d p.1.1 p.1.2 p.2.1 p.2.2} := by
    ext p
    exact graph_iff x _ _ _
  rw [he]
  exact (parallel_closed T d).preimage hc

omit [Nonempty X] in
private theorem move_cont (x : X) : Continuous
    (fun y : {y : X | Face.Rel T d y x} => move H y.prop) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro z
  apply continuous_of_isClosed_graph
  let g := fun p : {y : X | Face.Rel T d y x} × X => ((x,p.1.val),z,p.2)
  have hc : Continuous g :=
    (continuous_const.prodMk (continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_const.prodMk continuous_snd)
  have he : (fun y : {y : X | Face.Rel T d y x} => move H y.prop z).graph =
      g ⁻¹' {p | Parallel T d p.1.1 p.1.2 p.2.1 p.2.2} := by
    ext p
    exact (graph_iff x _ _ _).trans (by
      change Parallel T d x (move H p.1.prop x) z p.2 ↔ Parallel T d x p.1.val z p.2
      rw [move_self])
  change IsClosed (fun y : {y : X | Face.Rel T d y x} => move H y.prop z).graph
  rw [he]
  exact (parallel_closed T d).preimage hc

instance : CompactSpace (Vertical H) := by
  let x := Classical.arbitrary X
  have hc : IsClosed {y | Face.Rel T d y x} :=
    (rel_closed T d).preimage (show Continuous (fun y => (y,x)) from
      continuous_id.prodMk continuous_const)
  let : CompactSpace {y | Face.Rel T d y x} := isCompact_iff_compactSpace.mp hc.isCompact
  exact (show Surjective (fun y : {y | Face.Rel T d y x} => move H y.prop) from
    fun f => ⟨⟨f x, f.same x⟩,f.move_eq x⟩).compactSpace (move_cont x)

instance : IsTopologicalGroup (Vertical H) where
  continuous_mul := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro z
    exact action_cont.comp (continuous_fst.prodMk ((eval_cont z).comp continuous_snd))
  continuous_inv := by
    apply continuous_of_isClosed_graph
    have hc : Continuous (fun p : Vertical H × Vertical H => p.1 * p.2) := by
      apply continuous_induced_rng.mpr
      apply continuous_pi
      intro z
      exact action_cont.comp (continuous_fst.prodMk ((eval_cont z).comp continuous_snd))
    have he : (fun f : Vertical H => f⁻¹).graph = {p : Vertical H × Vertical H | p.1 * p.2 = 1} := by
      ext p
      change p.1⁻¹ = p.2 ↔ p.1 * p.2 = 1
      exact inv_eq_iff_mul_eq_one
    rw [he]
    exact isClosed_eq hc continuous_const

omit [Nonempty X] in
theorem simple_transitivity (x y : X) :
    Face.Rel T d y x ↔ ∃! f : Vertical H, f x = y := by
  constructor
  · intro h
    exact ⟨move H h,move_self H h,fun _ he => eq_at (he.trans (move_self H h).symm)⟩
  · rintro ⟨f,rfl,_⟩
    exact f.same _

end Vertical

end NilBohr.HKM
