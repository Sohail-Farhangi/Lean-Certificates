module

public import NilBohr.HKMDistal

/-!
# Completion of dynamical corners and uniqueness

We prove completion by applying face motions one axis at a time. This
makes the entire boundary below the final vertex constant. At each
step we take a limit of face motions with one weight zero. Previously
normalized boundary faces therefore remain constant. Distality allows
us to reverse the limiting motion.
-/

@[expose] public section

namespace NilBohr.HKM

open Set Function FiberRecurrence Face

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- All lower faces are dynamical cubes. Repeating a face along the omitted
axis gives a convenient dimension-preserving formulation. -/
def Corner (T : X ≃ₜ X) (v : V n X) : Prop :=
  ∀ i : Fin n, eraseFace i v ∈ Q T (Fin n)

def upToTop (v u : V n X) : Prop :=
  ∀ s, s ≠ Finset.univ → v s = u s

theorem corner_closed (T : X ≃ₜ X) :
    IsClosed {v : V n X | Corner T v} := by
  refine forall_closed fun i => isClosed_closure.preimage ?_
  exact continuous_pi fun s => continuous_apply _

theorem Corner.shift {T : X ≃ₜ X} {v : V n X} (h : Corner T v) (w : Fin n → ℤ) :
    Corner T (face T w v) := by
  intro i
  have he : eraseFace i (face T w v) = face T (eraseWeight i w) (eraseFace i v) := by
    funext s
    change (T ^ (∑ j ∈ s.erase i, w j)) (v (s.erase i)) =
      (T ^ (∑ j ∈ s, eraseWeight i w j)) (v (s.erase i))
    rw [eraseWeight_eq]
  rw [he]
  exact face_Q T _ (h i)

theorem upToTop.shift {T : X ≃ₜ X} {v u : V n X} (h : upToTop v u) (w : Fin n → ℤ) :
    upToTop (face T w v) (face T w u) :=
  fun s hs => congrArg (T ^ (∑ i ∈ s, w i)) (h _ hs)

variable [CompactSpace X] [T2Space X]

/-- Normalize one lower face without losing the equalities across that axis. -/
theorem normalize_one (T : X ≃ₜ X) (hm : ForwardMinimal T)
    (i : Fin n) (v : V n X) (hv : Corner T v) :
    ∃ u ∈ closure (range fun w => face T w v), (∀ s : Finset (Fin n), u (s.erase i) = v ∅) ∧
      ∀ s, v s = v (s.erase i) → u s = u (s.erase i) := by
  let K := closure {z : V n X | ∃ w : Fin n → ℤ, w i = 0 ∧ z = face T w v}
  have hc : IsClosed K := isClosed_closure
  have he : Continuous (eraseFace i : V n X → V n X) :=
    continuous_pi fun _ => continuous_apply _
  let B := closure (range fun w => face T w (eraseFace i v))
  have hB : (fun _ => v ∅) ∈ B := by
    have hstab (w : Fin n → ℤ) : MapsTo (face T w) B B := by
      apply MapsTo.closure _ (face T _).continuous
      rintro _ ⟨a,rfl⟩
      exact ⟨w+a,(shift_add T _ _ _).symm⟩
    refine recover_constant T hm _ B isClosed_closure hstab ?_ (eraseFace i v)
      (subset_closure ⟨0, face_zero T _⟩) (by simp [eraseFace])
    apply closure_minimal _ isClosed_closure
    rintro _ ⟨w,rfl⟩
    exact face_Q T w (hv i)
  have him : (fun _ => v ∅) ∈ eraseFace i '' K := by
    refine closure_minimal ?_ ((hc.isCompact.image he).isClosed.preimage he) hB
    rintro _ ⟨w,rfl⟩
    refine ⟨_,subset_closure ⟨eraseWeight i w, by simp [eraseWeight],rfl⟩,?_⟩
    funext s
    change (T ^ (∑ j ∈ s.erase i, eraseWeight i w j)) (v (s.erase i)) =
      (T ^ (∑ j ∈ s.erase i,w j)) (v ((s.erase i).erase i))
    rw [eraseWeight_eq, Finset.erase_idem]
  obtain ⟨u,hu,hue⟩ := him
  refine ⟨u, closure_mono ?_ hu, fun s => congrFun hue s, ?_⟩
  · rintro _ ⟨w,_,rfl⟩
    exact ⟨w,rfl⟩
  · intro s hs
    refine closure_minimal (t := {z : V n X | z s = z (s.erase i)}) ?_
      (isClosed_eq (continuous_apply _) (continuous_apply _)) hu
    rintro _ ⟨w,hw,rfl⟩
    change (T ^ (∑ j ∈ s,w j)) (v s) = (T ^ (∑ j ∈ s.erase i,w j)) (v (s.erase i))
    rw [Finset.sum_erase _ hw, hs]

/-- A corner can be made constant on every vertex except the top by
a pointwise limit of face actions. -/
theorem normalize (T : X ≃ₜ X) (hm : ForwardMinimal T) (v : V n X) (hv : Corner T v) :
    ∃ u ∈ closure (range fun w => face T w v), upToTop u (fun _ => v ∅) := by
  let K := closure (range fun w => face T w v)
  have hK (w) : MapsTo (face T w) K K := by
    apply MapsTo.closure _ (face T _).continuous
    rintro _ ⟨a,rfl⟩
    exact ⟨w+a,(shift_add T _ _ _).symm⟩
  have hbase (u) (hu : u ∈ K) : u ∅ = v ∅ := by
    refine closure_minimal (t := {z : V n X | z ∅ = v ∅}) ?_
      (isClosed_eq (continuous_apply _) continuous_const) hu
    rintro _ ⟨w,rfl⟩
    change (T ^ (∑ i ∈ (∅ : Finset (Fin n)), w i)) (v ∅) = v ∅
    simp
  have hin (u) (hu : u ∈ K) : Corner T u := by
    refine closure_minimal ?_ (corner_closed T) hu
    rintro _ ⟨w,rfl⟩
    exact hv.shift w
  have haux (A : Finset (Fin n)) : ∃ u ∈ K, ∀ s, ¬ A ⊆ s → u s = v ∅ := by
    induction A using Finset.induction_on with
    | empty => exact ⟨_, subset_closure ⟨0,rfl⟩, by simp⟩
    | @insert i A hi ih =>
      obtain ⟨u,hu,hA⟩ := ih
      obtain ⟨z,hz,hz₀,he⟩ := normalize_one T hm i u (hin u hu)
      refine ⟨z,closure_minimal ?_ isClosed_closure hz,?_⟩
      · rintro _ ⟨w,rfl⟩
        exact hK w hu
      · intro s hs
        rw [← hbase _ hu, ← hz₀ s]
        by_cases his : i ∈ s
        · have hh : ¬ A ⊆ s := fun hA => hs (Finset.insert_subset his hA)
          have hh' : ¬ A ⊆ s.erase i := fun hA => hh (hA.trans (Finset.erase_subset _ _))
          exact he s ((hA _ hh).trans (hA _ hh').symm)
        · rw [Finset.erase_eq_of_notMem his]
  obtain ⟨u,hu,he⟩ := haux Finset.univ
  exact ⟨u,hu,fun s hs => he s (fun h => hs (Finset.Subset.antisymm (Finset.subset_univ _) h))⟩

/-- Every compatible corner in a minimal distal system can be completed. -/
theorem complete {T : X ≃ₜ X} (hm : ForwardMinimal T) (hd : Distal T)
    (v : V n X) (hv : Corner T v) :
    ∃ u ∈ Q T (Fin n), upToTop v u := by
  let A := {p : V n X × V n X | p.2 ∈ Q T (Fin n) ∧ upToTop p.1 p.2}
  have hc : IsClosed A := (isClosed_closure.preimage continuous_snd).inter
    (forall_closed fun s => forall_closed fun _ => isClosed_eq
      ((continuous_apply s).comp continuous_fst) ((continuous_apply s).comp continuous_snd))
  let B := Prod.fst '' A
  have hB : IsClosed B := (hc.isCompact.image continuous_fst).isClosed
  obtain ⟨z,hz,he⟩ := normalize T hm v hv
  have hvB : v ∈ B := by
    refine hd.face_reflect B hB ?_ _ _ hz ⟨(z,fun _ => v ∅), ⟨constant_Q T _,he⟩,rfl⟩
    rintro w _ ⟨⟨a,b⟩,⟨hb,hab⟩,rfl⟩
    exact ⟨(face T w a, face T w b), ⟨face_Q _ _ hb,hab.shift w⟩,rfl⟩
  obtain ⟨⟨a,b⟩,⟨hb,hab⟩,ha⟩ := hvB
  change a = v at ha
  exact ⟨b,hb,ha ▸ hab⟩

/-- If the one-exception cube test is trivial in dimension n then the
top vertex is uniquely determined by its boundary in that dimension. -/
theorem unique {T : X ≃ₜ X} (hm : ForwardMinimal T)
    (h : ∀ x y, Rel T n x y → x = y)
    (v u : V n X) (hv : v ∈ Q T (Fin n)) (hu : u ∈ Q T (Fin n))
    (he : upToTop v u) : v = u := by
  classical
  by_contra hn
  have hne : v Finset.univ ≠ u Finset.univ := by
    intro h'
    apply hn
    funext s
    by_cases hs : s = Finset.univ
    · exact hs.symm ▸ h'
    · exact he s hs
  obtain ⟨D,hD,hdis,hdiag⟩ := distal_of_order h _ _ hne
  let W := V n X × V n X
  let B : Set W := closure (range fun w => (face T w v, face T w u))
  have hc : IsClosed B := isClosed_closure
  have hB : B ⊆ {p : W | p.1 ∈ Q T (Fin n) ∧ p.2 ∈ Q T (Fin n) ∧
      upToTop p.1 p.2 ∧ (p.1 Finset.univ, p.2 Finset.univ) ∈ D} := by
    have hq : IsClosed {p : W | p.1 ∈ Q T (Fin n) ∧ p.2 ∈ Q T (Fin n) ∧
        upToTop p.1 p.2 ∧ (p.1 Finset.univ, p.2 Finset.univ) ∈ D} :=
      (isClosed_closure.preimage continuous_fst).inter
        ((isClosed_closure.preimage continuous_snd).inter
          ((forall_closed fun s => forall_closed fun _ => isClosed_eq
            ((continuous_apply s).comp continuous_fst) ((continuous_apply s).comp continuous_snd)).inter
          (hD.preimage (((continuous_apply _).comp continuous_fst).prodMk
            ((continuous_apply _).comp continuous_snd)))))
    apply closure_minimal _ hq
    rintro _ ⟨w,rfl⟩
    exact ⟨face_Q T w hv, face_Q T w hu,he.shift w, hdiag _⟩
  have hst (w) : MapsTo (face T w) (Prod.fst '' B) (Prod.fst '' B) := by
    let g := fun p : W => (face T w p.1,face T w p.2)
    have hg : MapsTo g B B := by
      apply MapsTo.closure _ (((face T w).continuous.comp continuous_fst).prodMk
        ((face T w).continuous.comp continuous_snd))
      rintro _ ⟨a,rfl⟩
      exact ⟨w+a, Prod.ext (shift_add T _ _ _).symm (shift_add T _ _ _).symm⟩
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨_,hg hp,rfl⟩
  have h0 : v ∈ Prod.fst '' B := ⟨_,subset_closure ⟨0,rfl⟩,face_zero T _⟩
  obtain ⟨⟨a,b⟩,hab,ha⟩ := recover_constant T hm (v ∅) (Prod.fst '' B)
    (hc.isCompact.image continuous_fst).isClosed hst
    (by rintro _ ⟨p,hp,rfl⟩; exact (hB hp).1) _ h0 rfl
  change a = fun _ => v ∅ at ha
  subst a
  obtain ⟨_,hb,hbe,hbd⟩ := hB hab
  have heq : cut n (b Finset.univ) (v ∅) = fun s : Finset (Fin n) => b sᶜ := by
    funext s
    by_cases hs : s = ∅
    · simp [cut,hs]
    · have hsc : sᶜ ≠ Finset.univ := by simpa using hs
      exact (show cut n _ _ s = v ∅ by simp [cut,hs]).trans (hbe sᶜ hsc)
  have hrel : Rel T n (b Finset.univ) (v ∅) := by
    unfold Face.Rel
    rw [heq]
    exact reflect_Q T b hb
  change (v ∅, b Finset.univ) ∈ D at hbd
  rw [h _ _ hrel] at hbd
  exact hdis _ hbd

end NilBohr.HKM
