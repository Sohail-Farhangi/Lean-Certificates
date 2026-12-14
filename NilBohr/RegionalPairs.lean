module

public import NilBohr.FaceLayers

/-!
# From higher regional proximality to positive finite sums

The regional proximality condition is first written with simultaneous
limits. The two base points vary, the same face parameters act on both,
and every nonempty vertex has the same limit in the two cubes. In a
compact metric space this is the usual arbitrarily-small-distance test.
-/

@[expose] public section

namespace NilBohr

open Function Set FiberRecurrence Face

variable {X : Type} [TopologicalSpace X]

/-- For every dimension perturb the two initial points and use the same
face times until their corresponding nonempty vertices coalesce in the
limit. The base points tend to x and y, respectively. -/
def RegionallyProximalAllOrders (T : X ≃ₜ X) (x y : X) : Prop :=
  ∀ n : ℕ, ∃ a b : V n X, a ∅ = x ∧ b ∅ = y ∧
    (∀ s : Finset (Fin n), s.Nonempty → a s = b s) ∧
    (a,b) ∈ closure {z : V n X × V n X | ∃ u v : X, ∃ w : Fin n → ℤ,
      z = (face T w (fun _ => u), face T w (fun _ => v))}

namespace Face

variable {n : ℕ} [CompactSpace X] [T2Space X]

/-- The two simultaneously approximated cubes are the lower and upper
layers of one dynamical cube. -/
theorem paired_cubes (T : X ≃ₜ X) (hm : ForwardMinimal T)
    (a b : V n X)
    (hab : (a,b) ∈ closure {z : V n X × V n X | ∃ u v : X, ∃ w : Fin n → ℤ,
      z = (face T w (fun _ => u), face T w (fun _ => v))}) :
    (a,b) ∈ layers '' Q T (Fin (n+1)) := by
  refine closure_minimal ?_ (isClosed_closure.isCompact.image layers_cont).isClosed hab
  rintro _ ⟨u,v,w,rfl⟩
  let f := fun y => (face T w (fun _ => u), face T w (fun _ => y))
  have hf : Continuous f :=
    continuous_const.prodMk ((face T w).continuous.comp (continuous_pi fun _ => continuous_id))
  refine minimal_image_subset hm f hf (layers '' Q T (Fin (n+1)))
    (isClosed_closure.isCompact.image layers_cont).isClosed u ?_ v
  intro m
  refine ⟨_,face_Q T (Fin.cons (m : ℤ) w) (constant_Q T u),?_⟩
  apply Prod.ext
  · simp only [layers, f, lo_face, Fin.cons_succ]
    rfl
  · simp only [layers, f]
    rw [hi_face, diag_comm]
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact congrArg (face T w) (funext fun _ => FiberRecurrence.zpow_iterate T m u)

/-- A cube with matching nonempty vertices on both layers can be moved
to one with every nonempty vertex equal to the upper base point. -/
theorem coalesce (T : X ≃ₜ X) (hm : ForwardMinimal T)
    (z : V (n+1) X) (hz : z ∈ Q T (Fin (n+1)))
    (x y : X) (hx : lo z ∅ = x) (hy : hi z ∅ = y)
    (he : ∀ s : Finset (Fin n), s.Nonempty → lo z s = hi z s) :
    ∃ v ∈ Q T (Fin (n+1)), v ∅ = x ∧
      ∀ s : Finset (Fin (n+1)), s.Nonempty → v s = y := by
  let K : Set (V (n+1) X) := {v | v ∈ Q T (Fin (n+1)) ∧ lo v ∅ = x ∧
    ∀ s : Finset (Fin n), s.Nonempty → lo v s = hi v s}
  have hK : IsClosed K := isClosed_closure.inter
    ((isClosed_eq ((continuous_apply _).comp (continuous_fst.comp layers_cont))
      continuous_const).inter (forall_closed fun s => forall_closed fun _ =>
        isClosed_eq ((continuous_apply s).comp (continuous_fst.comp layers_cont))
          ((continuous_apply s).comp (continuous_snd.comp layers_cont))))
  have hL : hi '' K ⊆ Q T (Fin n) := by
    rintro _ ⟨v, hv, rfl⟩
    refine MapsTo.closure ?_ (continuous_snd.comp layers_cont) hv.1
    rintro _ ⟨w,u,rfl⟩
    change hi (face T w (fun _ => u)) ∈ {z | ∃ w : Fin n → ℤ, ∃ x : X, z = face T w (fun _ => x)}
    rw [hi_face, diag_comm]
    exact ⟨_, (T ^ w 0) u, rfl⟩
  have hI : ∀ w, MapsTo (face T w) (hi '' K) (hi '' K) := by
    rintro w _ ⟨v, hv, rfl⟩
    let w' : Fin (n+1) → ℤ := Fin.cons 0 w
    have hl : lo (face T w' v) = face T w (lo v) := by simp [lo_face, w']
    have hh : hi (face T w' v) = face T w (hi v) := by
      simp only [hi_face, w', Fin.cons_zero, Fin.cons_succ]
      rfl
    refine ⟨_, ⟨face_Q T _ hv.1, ?_, ?_⟩, hh⟩
    · rw [hl]
      change (T ^ (∑ i ∈ (∅ : Finset (Fin n)), w i)) (lo v ∅) = x
      simp [hv.2.1]
    · intro s hs
      rw [hl,hh]
      exact congrArg (T ^ (∑ i ∈ s, w i)) (hv.2.2 s hs)
  obtain ⟨v,hv,hh⟩ := recover_constant T hm y (hi '' K)
    (hK.isCompact.image (continuous_snd.comp layers_cont)).isClosed hI hL
    (hi z) ⟨z,⟨hz,hx,he⟩,rfl⟩ hy
  refine ⟨v, hv.1, by simpa [lo] using hv.2.1, ?_⟩
  intro s hs
  let b := Finset.univ.filter (fun i : Fin n => i.succ ∈ s)
  by_cases h0 : 0 ∈ s
  · have ht : s = insert 0 (b.map (Fin.succEmb n)) := by
      ext i
      cases i using Fin.cases <;> simp [b, h0]
    rw [ht]
    exact congrFun hh b
  · have ht : s = b.map (Fin.succEmb n) := by
      ext i
      cases i using Fin.cases <;> simp [b, h0]
    have hb : b.Nonempty := by
      rw [ht] at hs
      exact Finset.map_nonempty.mp hs
    rw [ht]
    exact (hv.2.2 _ hb).trans (congrFun hh b)

end Face

theorem RegionallyProximalAllOrders.facePair [CompactSpace X] [T2Space X]
    {T : X ≃ₜ X} {x y : X} (h : RegionallyProximalAllOrders T x y)
    (hm : ForwardMinimal T) : FacePair T x y := by
  intro m
  cases m with
  | zero =>
    refine subset_closure ⟨0, ?_⟩
    funext s
    obtain ⟨i, _⟩ := s.prop
    exact Fin.elim0 i
  | succ n =>
    obtain ⟨a,b,hx,hy,he,hab⟩ := h n
    obtain ⟨z,hz,heq⟩ := paired_cubes T hm a b hab
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
    obtain ⟨v,hv,hv₀,hv'⟩ := coalesce T hm z hz x y hx hy he
    let f := fun u : V (n+1) X => fun s : {s : Finset (Fin (n+1)) // s.Nonempty} => u s.val
    have hf : Continuous f := continuous_pi fun _ => continuous_apply _
    have hf' : f v = fun _ => y := funext fun s => hv' _ s.prop
    rw [← hf']
    exact MapsTo.closure (by rintro _ ⟨w,rfl⟩; exact ⟨w,rfl⟩) hf (corner T hm x y v hv hv₀ hv')

end NilBohr
