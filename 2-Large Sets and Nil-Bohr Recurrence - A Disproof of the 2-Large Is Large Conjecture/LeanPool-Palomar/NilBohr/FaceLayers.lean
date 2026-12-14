module

public import NilBohr.FaceActions

/-!
# The unique minimal subset of a cube fiber

The two layers indexed by absence and presence of the first generator
carry the lower face action and the full cube action respectively. We
apply the compact semigroup lemma to a closed invariant set after the
lower layer has been made constant by induction.
-/

@[expose] public section

namespace NilBohr.Face

open Function Set FiberRecurrence

variable {n : ℕ} {X : Type}

abbrev V (n : ℕ) (X : Type) := Cube (Fin n) X

def lo (v : V (n+1) X) : V n X := fun s => v (s.map (Fin.succEmb n))

def hi (v : V (n+1) X) : V n X := fun s => v (insert 0 (s.map (Fin.succEmb n)))

def layers (v : V (n+1) X) := (lo v, hi v)

theorem layers_injective : Injective (layers (n := n) (X := X)) := by
  intro v w h
  obtain ⟨hl, hh⟩ := Prod.mk.inj h
  funext s
  let b := Finset.univ.filter (fun i : Fin n => i.succ ∈ s)
  by_cases hs : 0 ∈ s
  · have ht : s = insert 0 (b.map (Fin.succEmb n)) := by
      ext i
      cases i using Fin.cases <;> simp [b, hs]
    rw [ht]
    exact congrFun hh b
  · have ht : s = b.map (Fin.succEmb n) := by
      ext i
      cases i using Fin.cases <;> simp [b, hs]
    rw [ht]
    exact congrFun hl b

variable [TopologicalSpace X]

theorem layers_cont : Continuous (layers (n := n) (X := X)) :=
  (continuous_pi fun _ => continuous_apply _).prodMk (continuous_pi fun _ => continuous_apply _)

theorem lo_face (T : X ≃ₜ X) (v : V (n+1) X) (w : Fin (n+1) → ℤ) :
    lo (face T w v) = face T (fun i => w i.succ) (lo v) := by
  funext s
  change (T ^ (∑ i ∈ s.map (Fin.succEmb n), w i)) (lo v s) =
    (T ^ (∑ i ∈ s, w i.succ)) (lo v s)
  rw [Finset.sum_map]
  rfl

theorem hi_face (T : X ≃ₜ X) (v : V (n+1) X) (w : Fin (n+1) → ℤ) :
    hi (face T w v) = diag T (w 0) (face T (fun i => w i.succ) (hi v)) := by
  funext s
  change (T ^ (∑ i ∈ insert 0 (s.map (Fin.succEmb n)), w i)) (hi v s) =
    (T ^ w 0) ((T ^ (∑ i ∈ s, w i.succ)) (hi v s))
  rw [Finset.sum_insert (by simp), Finset.sum_map, zpow_zpow_apply]
  rfl

def paired (T : X ≃ₜ X) (n : ℕ) : Set (Maps (V n X)) :=
  {p | ∃ w : Fin n → ℤ, ∃ a : ℤ, p.1 = face T w ∧ p.2 = diag T a ∘ face T w}

theorem paired_maps (T : X ≃ₜ X) (K : Set (V (n+1) X))
    (hf : ∀ w, MapsTo (face T w) K K)
    (p) (hp : p ∈ paired T n) (v w) (hv : (v,w) ∈ layers '' K) :
    (p.1 v, p.2 w) ∈ layers '' K := by
  obtain ⟨u,hu,he⟩ := hv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  obtain ⟨q,a,hp₁,hp₂⟩ := hp
  refine ⟨_, hf (Fin.cons a q) hu, ?_⟩
  simp [layers, lo_face, hi_face, hp₁, hp₂]

theorem paired_mul (T : X ≃ₜ X) (p) (hp : p ∈ paired T n) (q) (hq : q ∈ paired T n) :
    mul p q ∈ paired T n := by
  obtain ⟨v,a,hp₁,hp₂⟩ := hp
  obtain ⟨w,b,hq₁,hq₂⟩ := hq
  refine ⟨v+w,a+b,?_,?_⟩
  · funext z
    simp [mul, hp₁, hq₁, shift_add]
  · funext z
    simp only [mul, hp₂, hq₂, comp_apply]
    rw [← diag_comm, shift_add]
    exact funext fun _ => zpow_zpow_apply T a b _

theorem paired_diag (T : X ≃ₜ X) (a : ℤ) : (id, ⇑(diag T a)) ∈ paired T n := by
  refine ⟨0,a,funext fun z => (face_zero T z).symm,?_⟩
  funext z
  simp [face_zero]

theorem lower_Q (T : X ≃ₜ X) : MapsTo lo (Q T (Fin (n+1))) (Q T (Fin n)) := by
  apply MapsTo.closure _ (continuous_fst.comp layers_cont)
  rintro _ ⟨w,x,rfl⟩
  exact ⟨_,x,lo_face T _ _⟩

theorem layers_Q (T : X ≃ₜ X) (v : V (n+1) X) (hv : v ∈ Q T (Fin (n+1))) :
    layers v ∈ closure {z : V n X × V n X | z.1 ∈ Q T (Fin n) ∧
      ∃ m : ℤ, z.2 = diag T m z.1} := by
  refine MapsTo.closure ?_ layers_cont hv
  rintro _ ⟨w,x,rfl⟩
  change lo (face T w (fun _ => x)) ∈ Q T (Fin n) ∧ ∃ m : ℤ,
    hi (face T w (fun _ => x)) = diag T m (lo (face T w (fun _ => x)))
  rw [lo_face, hi_face]
  exact ⟨face_Q T _ (constant_Q T x), _, rfl⟩

variable [CompactSpace X] [T2Space X]

theorem layers_meet (T : X ≃ₜ X) (hm : ForwardMinimal T)
    (x : X) (K : Set (V (n+1) X)) (hc : IsClosed K)
    (hf : ∀ w, MapsTo (face T w) K K)
    (v : V (n+1) X) (hv : v ∈ K) (hvQ : v ∈ Q T (Fin (n+1)))
    (hl : lo v = fun _ => x) : (K ∩ P T (Fin (n+1)) x).Nonempty := by
  have hglue := glue (paired T n) ⟨_, paired_diag T 0⟩
    (by
      rintro p ⟨w, a, h₁, h₂⟩
      rw [h₁,h₂]
      exact ⟨(face T w).continuous, (diag T a).continuous.comp (face T w).continuous⟩)
    (paired_mul T) (fun a => diag T a) (paired_diag T)
    (fun _ => x) (Q T (Fin n)) (by
      intro A hA hcA hAQ hstable
      refine cube_minimal T hm A hcA ?_ ?_ hA hAQ
      · intro w
        have he : (diag T 0 : V n X → V n X) = id := rfl
        exact hstable (face T w, face T w) ⟨w,0,rfl,by rw [he]; rfl⟩
      · intro m
        exact hstable _ (paired_diag T m))
    (by
      rintro p ⟨w, a, _, h₂⟩
      rw [h₂]
      exact diag_Q T a (face_Q T w (constant_Q T x)))
    isClosed_closure (layers '' P T (Fin (n+1)) x) (layers '' K)
    (isClosed_closure.isCompact.image layers_cont).isClosed
    (hc.isCompact.image layers_cont).isClosed
    (paired_maps T _ (fun w => face_preserves T w x)) (paired_maps T _ hf)
    ⟨_, constant_P T x, rfl⟩ (hi v)
    ⟨v,hv,Prod.ext hl rfl⟩ (by rw [← hl]; exact layers_Q T v hvQ)
  obtain ⟨_, ⟨u,hu,rfl⟩, w, hw, he⟩ := hglue
  exact ⟨u, layers_injective he ▸ hw, hu⟩

/-- Shao–Ye Proposition 5.2, in the form that every closed face-invariant
family of genuine cubes contains the constant cube based at the empty
coordinate of each of its elements. -/
theorem recover_constant (T : X ≃ₜ X) (hm : ForwardMinimal T) (x : X)
    (K : Set (V n X)) (hc : IsClosed K)
    (hf : ∀ w, MapsTo (face T w) K K)
    (hQ : K ⊆ Q T (Fin n)) (v : V n X) (hv : v ∈ K) (hx : v ∅ = x) :
    (fun _ => x) ∈ K := by
  induction n with
  | zero =>
    have he : v = fun _ => x := by
      funext s
      rw [show s = ∅ from Finset.eq_empty_of_forall_notMem fun i => Fin.elim0 i]
      exact hx
    exact he ▸ hv
  | succ n ih =>
    have hl : (fun _ => x) ∈ lo '' K := by
      refine ih _ (hc.isCompact.image (continuous_fst.comp layers_cont)).isClosed ?_
        ?_ (lo v) ⟨_, hv, rfl⟩ ?_
      · rintro w _ ⟨u, hu, rfl⟩
        refine ⟨_,hf (Fin.cons 0 w) hu,?_⟩
        simp [lo_face]
      · rintro _ ⟨u,hu,rfl⟩
        exact lower_Q T (hQ hu)
      · simpa [lo] using hx
    obtain ⟨w,hw,hl⟩ := hl
    exact face_minimal T hm x K hc hf (layers_meet T hm x K hc hf w hw (hQ hw) hl)

theorem corner (T : X ≃ₜ X) (hm : ForwardMinimal T) (x y : X)
    (v : V n X) (hv : v ∈ Q T (Fin n)) (hx : v ∅ = x)
    (hy : ∀ s : Finset (Fin n), s.Nonempty → v s = y) : v ∈ P T (Fin n) x := by
  let K := closure (range fun w => face T w v)
  have hK : ∀ w, MapsTo (face T w) K K := by
    intro w
    apply MapsTo.closure _ (face T w).continuous
    rintro _ ⟨u,rfl⟩
    exact ⟨w+u,(shift_add T w u _).symm⟩
  have hQ : K ⊆ Q T (Fin n) := by
    apply closure_minimal _ isClosed_closure
    rintro _ ⟨w,rfl⟩
    exact face_Q T w hv
  have hk : (fun _ => x) ∈ K := recover_constant T hm x K isClosed_closure hK hQ v
    (subset_closure ⟨0,face_zero T v⟩) hx
  let f := fun u : V n X => fun s : Finset (Fin n) => if s = ∅ then x else u s
  have hf : Continuous f := by
    apply continuous_pi
    intro s
    by_cases hs : s = ∅
    · simp only [f, hs, ↓reduceIte]
      exact continuous_const
    · simp only [f, hs, ↓reduceIte]
      exact continuous_apply _
  have hf' (w : Fin n → ℤ) (u : V n X) : f (face T w u) = face T w (f u) := by
    funext s
    change (if s = ∅ then x else (T ^ (∑ i ∈ s, w i)) (u s)) =
      (T ^ (∑ i ∈ s, w i)) (if s = ∅ then x else u s)
    split
    · subst s
      simp
    · rfl
  have he : f (fun _ => y) = v := by
    funext s
    by_cases hs : s = ∅
    · simp [f, hs, hx]
    · simp [f, hs, hy s (Finset.nonempty_iff_ne_empty.mpr hs)]
  have hx' : (fun _ => x) ∈ f '' P T (Fin n) y := by
    refine closure_minimal ?_ (isClosed_closure.isCompact.image hf).isClosed hk
    rintro _ ⟨w,rfl⟩
    refine ⟨_,face_preserves T w y (constant_P T y),?_⟩
    rw [hf', he]
  obtain ⟨z,hz,hz'⟩ := hx'
  have hh : (fun _ => y) ∈ f ⁻¹' P T (Fin n) x := by
    refine face_minimal T hm y _ (isClosed_closure.preimage hf) ?_
      ⟨z,show f z ∈ P T (Fin n) x from hz'.symm ▸ constant_P T x,hz⟩
    intro w u hu
    change f (face T w u) ∈ P T (Fin n) x
    rw [hf']
    exact face_preserves T w x hu
  change f (fun _ => y) ∈ P T (Fin n) x at hh
  rwa [he] at hh

end NilBohr.Face
