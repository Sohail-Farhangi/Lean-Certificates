module

public import NilBohr.HKMLocalChart

/-!
# Vertical modifications of dynamical cubes

A vertical modification commutes with all the face operations. Thus it
preserves cubes as soon as it takes constant cubes to cubes. In dimension
d this works for an arbitrary modification. In dimension d+1 it works
precisely when its signed sum is zero.
-/

@[expose] public section

namespace NilBohr.HKM

open Set Function Filter FiberRecurrence Face

variable {X : Type} [TopologicalSpace X] {T : X ≃ₜ X} {d n : ℕ}

def toggle (i : Fin n) (s : Vertex n) : Vertex n :=
  if i ∈ s then s.erase i else insert i s

theorem toggle_cube (i : Fin n) : CubeMap (toggle i) := by
  intro w
  refine ⟨w i,fun j => w j + if i = j then -2 * w i else 0,?_⟩
  intro s
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq]
  by_cases h : i ∈ s
  · simp only [toggle,h,↓reduceIte]
    have hh := Finset.add_sum_erase s w h
    omega
  · simp [toggle,h]

theorem toggle_toggle (i : Fin n) : Involutive (toggle i) := by
  intro s
  by_cases h : i ∈ s <;> simp [toggle,h]

def reindex (σ : Equiv.Perm (Fin n)) (s : Vertex n) : Vertex n := s.map σ.toEmbedding

theorem reindex_cube (σ : Equiv.Perm (Fin n)) : CubeMap (reindex σ) := by
  intro w
  exact ⟨0,w ∘ σ,fun s => by simp [reindex,Finset.sum_map]⟩

theorem reindex_symm (σ : Equiv.Perm (Fin n)) (s : Vertex n) :
    reindex σ (reindex σ.symm s) = s := by
  ext i
  simp [reindex]

/-- A coefficient configuration that repeats in the i-th direction. -/
def Repeats {A : Type} (i : Fin n) (β : V n A) : Prop :=
  ∀ s, β s = β (s.erase i)

theorem repeats_duplicate {i : Fin (n+1)} {v : V (n+1) X} (h : Repeats i v)
    (hq : ∀ u : V n X, (∀ s, ∃ t, u s = v t) → u ∈ Q T (Fin n)) :
    v ∈ Q T (Fin (n+1)) := by
  let σ := Equiv.swap (0 : Fin (n+1)) i
  let w := v ∘ reindex σ
  have he : hi w = lo w := by
    funext s
    let t := s.map (Fin.succEmb n)
    have hnot : i ∉ reindex σ t := by
      simp [reindex,σ,t]
    change v (reindex σ (insert 0 t)) = v (reindex σ t)
    rw [h]
    simpa [reindex,σ] using congrArg v (Finset.erase_eq_of_notMem hnot)
  have hv : lo w ∈ Q T (Fin n) := hq _ fun s => ⟨_,rfl⟩
  have hw : w ∈ Q T (Fin (n+1)) := by
    rw [← stack_layers w,he]
    exact duplicate T hv
  have hback : w ∘ reindex σ.symm = v := funext fun s => congrArg v (reindex_symm σ s)
  exact hback ▸ map_cube T (reindex_cube σ.symm) hw

variable [CompactSpace X] [T2Space X] [Nonempty X] {H : FiniteOrder T d}

/-- Additive notation for the structure group. -/
abbrev FiberGroup (H : FiniteOrder T d) := Additive (Vertical H)

def act (a : FiberGroup H) (x : X) : X := a.toMul x

omit [CompactSpace X] [T2Space X] [Nonempty X] in
theorem act_zero (x : X) : act (0 : FiberGroup H) x = x := rfl

omit [Nonempty X] in
theorem act_add (a b : FiberGroup H) (x : X) : act (a+b) x = act a (act b x) := rfl

omit [CompactSpace X] [Nonempty X] in
theorem act_free {a b : FiberGroup H} {x : X} (h : act a x = act b x) : a = b :=
  congrArg Additive.ofMul (Vertical.eq_at (f := a.toMul) (g := b.toMul) h)

theorem act_cont : Continuous (fun p : FiberGroup H × X => act p.1 p.2) :=
  Vertical.action_cont

def modify (β : V n (FiberGroup H)) (v : V n X) : V n X := fun s => act (β s) (v s)

omit [CompactSpace X] [T2Space X] [Nonempty X] in
theorem modify_zero (v : V n X) : modify (0 : V n (FiberGroup H)) v = v := rfl

omit [Nonempty X] in
theorem modify_add (β γ : V n (FiberGroup H)) (v : V n X) :
    modify (β+γ) v = modify β (modify γ v) := rfl

theorem modify_cont : Continuous (fun p : V n (FiberGroup H) × V n X => modify p.1 p.2) :=
  continuous_pi fun s => (act_cont (H := H)).comp
    (show Continuous (fun p : V n (FiberGroup H) × V n X => (p.1 s,p.2 s)) from
      ((continuous_apply s).comp continuous_fst).prodMk ((continuous_apply s).comp continuous_snd))

/-- Testing vertical maps on constants suffices. -/
theorem modify_cube (β : V n (FiberGroup H))
    (hc : ∀ x : X, modify β (fun _ => x) ∈ Q T (Fin n)) :
    MapsTo (modify β) (Q T (Fin n)) (Q T (Fin n)) := by
  have hm : Continuous (modify β) := modify_cont.comp (continuous_const.prodMk continuous_id)
  intro v hv
  refine closure_minimal ?_ (isClosed_closure.preimage hm) hv
  rintro _ ⟨w,x,rfl⟩
  have he : modify β (face T w (fun _ => x)) = face T w (modify β (fun _ => x)) :=
    funext fun s => semiconj_zpow (β s).toMul.equiv _ _
  rw [mem_preimage,he]
  exact face_Q T w (hc x)


/-- A coefficient supported on one vertex. -/
def delta {A : Type} [Zero A] (s : Vertex n) (a : A) : V n A :=
  fun t => if t = s then a else 0

theorem modify_single (s : Vertex d) (a : FiberGroup H) :
    MapsTo (modify (delta s a)) (Q T (Fin d)) (Q T (Fin d)) := by
  suffices h : ∀ F : Vertex d, ∀ t : Vertex d, tᶜ = F →
      MapsTo (modify (delta t a)) (Q T (Fin d)) (Q T (Fin d)) from h sᶜ s rfl
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro t ht
    have ht' : t = Finset.univ := by simpa using congrArg (fun S : Vertex d => Sᶜ) ht
    subst t
    apply modify_cube
    intro x
    have he : modify (delta (Finset.univ : Vertex d) a) (fun _ => x) = tip d x (act a x) := by
      funext s
      by_cases hs : s = Finset.univ <;> simp [tip,modify,delta,hs,act_zero]
    rw [he]
    exact (tip_iff _ _ _).mpr (a.toMul.same x)
  | @insert i F hi ih =>
    intro t ht
    have hnot : i ∉ t := Finset.mem_compl.mp (by rw [ht]; simp)
    have he : (insert i t)ᶜ = F := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [hi]
      · simp only [Finset.mem_compl,Finset.mem_insert, hj, false_or]
        exact (Finset.mem_compl.symm.trans (ht ▸ (by simp [hj])))
    intro v hv
    have hq := map_cube T (toggle_cube i) (ih _ he (map_cube T (toggle_cube i) hv))
    have hh : modify (delta (insert i t) a) (v ∘ toggle i) ∘ toggle i =
        modify (delta t a) v := by
      funext s
      have heq : toggle i s = insert i t ↔ s = t := by
        rw [show insert i t = toggle i t by simp [toggle,hnot]]
        exact (toggle_toggle i).injective.eq_iff
      simp only [comp_apply,modify,delta,heq,toggle_toggle i s]
    exact (show _ ∈ Q T (Fin d) from hh ▸ hq)

theorem modify_any (β : V d (FiberGroup H)) :
    MapsTo (modify β) (Q T (Fin d)) (Q T (Fin d)) := by
  have h (F : Finset (Vertex d)) :
      MapsTo (modify (∑ s ∈ F, delta s (β s))) (Q T (Fin d)) (Q T (Fin d)) := by
    induction F using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact fun _ hv => hv
    | @insert i F hi ih =>
      rw [Finset.sum_insert hi]
      exact fun v hv => modify_single i (β i) (ih hv)
  have he : (∑ s : Vertex d, delta s (β s)) = β := by
    funext t
    simp [Finset.sum_apply,delta]
  exact he ▸ h Finset.univ

theorem modify_repeats (i : Fin (d+1)) {β : V (d+1) (FiberGroup H)} (hb : Repeats i β) :
    MapsTo (modify β) (Q T (Fin (d+1))) (Q T (Fin (d+1))) := by
  apply modify_cube
  intro x
  apply repeats_duplicate (i := i)
  · intro s
    exact congrArg (fun a => act a x) (hb s)
  · intro u h
    choose j hj using h
    exact (show modify (β ∘ j) (fun _ => x) = u from (funext hj).symm) ▸
      modify_any (β ∘ j) (constant_Q T x)

end NilBohr.HKM
