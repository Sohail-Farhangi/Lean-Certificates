module

public import NilBohr.RegionalPairs
public import NilBohr.JointFactor

/-!
# The relation defined by a dynamical cube with one exceptional vertex

We derive closedness, invariance, and transitivity from the results about
face orbits. We also prove that a factor identifying the related pairs
is distal, using an idempotent obtained from a proximal pair.
-/

@[expose] public section

namespace NilBohr.Face

open Function Set FiberRecurrence

variable {n : ℕ} {X Y : Type}

def cut (n : ℕ) (x y : X) : V n X := fun s => if s = ∅ then x else y

variable [TopologicalSpace X]

def Rel (T : X ≃ₜ X) (n : ℕ) (x y : X) : Prop := cut n x y ∈ Q T (Fin n)

theorem rel_closed (T : X ≃ₜ X) (n : ℕ) :
    IsClosed {z : X × X | Rel T n z.1 z.2} := by
  have hc : Continuous (fun z : X × X => cut n z.1 z.2) := by
    apply continuous_pi
    intro i
    by_cases hi : i = ∅
    · simp only [cut, hi, ↓reduceIte]
      exact continuous_fst
    · simp only [cut, hi, ↓reduceIte]
      exact continuous_snd
  exact isClosed_closure.preimage hc

theorem rel_diag (T : X ≃ₜ X) (n : ℕ) (x : X) : Rel T n x x := by
  unfold Rel
  rw [show cut n x x = (fun _ => x) by funext s; simp [cut]]
  exact constant_Q T x

theorem Rel.invariant {T : X ≃ₜ X} {a b : X} (h : Rel T n a b) (k : ℤ) :
    Rel T n ((T ^ k) a) ((T ^ k) b) := by
  have he : cut n ((T ^ k) a) ((T ^ k) b) = diag T k (cut n a b) := by
    funext s
    change (if s = ∅ then _ else _) = (T ^ k) (if s = ∅ then _ else _)
    split <;> rfl
  unfold Rel
  exact he.symm ▸ diag_Q T k h

variable [CompactSpace X] [T2Space X]

theorem Rel.in_P {T : X ≃ₜ X} (hm : ForwardMinimal T) {x y : X} (h : Rel T n x y) :
    cut n x y ∈ P T (Fin n) x :=
  corner T hm x y _ h (by simp [cut]) (fun s hs => by simp [cut,hs.ne_empty])

omit [CompactSpace X] [T2Space X] in
theorem replace_base {T : X ≃ₜ X} {x y z : X} (h : cut n x y ∈ P T (Fin n) x)
    (h' : cut n y z ∈ P T (Fin n) y) : cut n x z ∈ P T (Fin n) x := by
  let f : V n X → V n X := fun v s => if s = ∅ then x else v s
  have hc : Continuous f := by
    apply continuous_pi
    intro s
    by_cases hs : s = ∅
    · simp only [f, hs, ↓reduceIte]
      exact continuous_const
    · simp only [f, hs, ↓reduceIte]
      exact continuous_apply _
  have he : f (cut n y z) = cut n x z := by
    funext s
    by_cases hs : s = ∅ <;> simp [f,cut,hs]
  rw [← he]
  refine closure_minimal (t := f ⁻¹' P T (Fin n) x) ?_ (isClosed_closure.preimage hc) h'
  rintro _ ⟨w, rfl⟩
  have hh : f (face T w (fun _ => y)) = face T w (cut n x y) := by
    funext s
    change (if s = ∅ then x else (T ^ (∑ i ∈ s, w i)) y) =
      (T ^ (∑ i ∈ s, w i)) (if s = ∅ then x else y)
    split
    · subst s
      simp
    · rfl
  change f (face T w (fun _ => y)) ∈ P T (Fin n) x
  exact hh.symm ▸ face_preserves T w x h

omit [CompactSpace X] [T2Space X] in
theorem P_Q (T : X ≃ₜ X) (x : X) : P T (Fin n) x ⊆ Q T (Fin n) := by
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨w,rfl⟩
  exact face_Q T w (constant_Q T x)

theorem Rel.symm {T : X ≃ₜ X} (hm : ForwardMinimal T) {x y : X} (h : Rel T n x y) :
    Rel T n y x := by
  let f : V n X → V n X := fun v s => if s = ∅ then x else v s
  have hc : Continuous f := by
    apply continuous_pi
    intro s
    by_cases hs : s = ∅
    · simp only [f, hs, ↓reduceIte]
      exact continuous_const
    · simp only [f, hs, ↓reduceIte]
      exact continuous_apply _
  have hh : (fun _ => x) ∈ f '' P T (Fin n) y := by
    refine face_minimal T hm x _ (isClosed_closure.isCompact.image hc).isClosed ?_
      ⟨_, ⟨_,constant_P T y,rfl⟩, h.in_P hm⟩
    rintro w _ ⟨v,hv,rfl⟩
    refine ⟨_,face_preserves T w y hv,?_⟩
    funext s
    change (if s = ∅ then x else (T ^ (∑ i ∈ s, w i)) (v s)) =
      (T ^ (∑ i ∈ s, w i)) (if s = ∅ then x else v s)
    split
    · subst s
      simp
    · rfl
  obtain ⟨v,hv,he⟩ := hh
  have hv₀ : v ∅ = y := by
    refine closure_minimal (t := {z : V n X | z ∅ = y}) ?_
      (isClosed_eq (continuous_apply _) continuous_const) hv
    rintro _ ⟨w,rfl⟩
    change (T ^ (∑ i ∈ (∅ : Finset (Fin n)), w i)) y = y
    simp
  have hv' : v = cut n y x := by
    funext s
    by_cases hs : s = ∅
    · simp [cut,hs,hv₀]
    · simpa [cut, f,hs] using congrFun he s
  unfold Rel
  exact hv' ▸ P_Q T y hv

def relation (T : X ≃ₜ X) (hm : ForwardMinimal T) (n : ℕ) : Setoid X where
  r := Rel T n
  iseqv := ⟨rel_diag _ _, fun h => h.symm hm,
    fun h₁ h₂ => P_Q _ _ (replace_base (h₁.in_P hm) (h₂.in_P hm))⟩

omit [CompactSpace X] [T2Space X] in
theorem semiconj_zpow {T : X ≃ₜ X} [TopologicalSpace Y] {R : Y ≃ₜ Y}
    {π : X → Y} (he : Semiconj π T R) (k : ℤ) (x : X) :
    π ((T ^ k) x) = (R ^ k) (π x) := by
  cases k with
  | ofNat n =>
    change π ((T ^ (n : ℤ)) x) = (R ^ (n : ℤ)) (π x)
    rw [FiberRecurrence.zpow_iterate, FiberRecurrence.zpow_iterate, he.iterate_right]
  | negSucc n =>
    apply (R ^ ((n+1 : ℕ) : ℤ)).injective
    rw [zpow_zpow_apply, FiberRecurrence.zpow_iterate, ← he.iterate_right,
      ← FiberRecurrence.zpow_iterate, zpow_zpow_apply,
      show ((n+1 : ℕ) : ℤ) + Int.negSucc n = 0 by omega]
    rfl

omit [CompactSpace X] [T2Space X] in
private theorem Rel.of_idempotent (T : X ≃ₜ X)
    (u : X → X) (hu : u ∈ closure (range fun k : ℤ => ⇑(T ^ k)))
    (hdup : ∀ x, u (u x) = u x) (x : X) (n : ℕ) :
    Rel T n x (u x) := by
  classical
  let v : V n X := fun _ => x
  let K := P T (Fin n) x
  have hv : v ∈ K := constant_P T x
  have hc : IsClosed K := isClosed_closure
  have hf := fun w : Fin n → ℤ => face_preserves T w x
  let applyAt (b : Finset (Fin n)) : Cube (Fin n) X :=
    fun s => if ∃ i ∈ b, i ∈ s then u (v s) else v s
  have ha : ∀ b, applyAt b ∈ K := by
    intro b
    induction b using Finset.induction_on with
    | empty => simpa [applyAt] using hv
    | @insert a b _ ih =>
      let g := fun f : X → X => fun s : Finset (Fin n) =>
        if a ∈ s then f (applyAt b s) else applyAt b s
      have hg : Continuous g := by
        apply continuous_pi
        intro s
        by_cases hs : a ∈ s
        · simpa [g, hs] using (show Continuous (fun p : X → X => p (applyAt b s)) from continuous_apply _)
        · simp only [g, hs, ↓reduceIte]
          exact continuous_const
      have hgu : g u ∈ K := by
        refine closure_minimal (t := g ⁻¹' K) ?_ (hc.preimage hg) hu
        rintro _ ⟨m,rfl⟩
        change g ⇑(T ^ m) ∈ K
        have he : g ⇑(T ^ m) = face T (fun i => if a = i then m else 0) (applyAt b) := by
          funext s
          change (if a ∈ s then _ else _) =
            (T ^ (∑ i ∈ s, if a = i then m else 0)) (applyAt b s)
          by_cases hs : a ∈ s <;> simp [hs]
        rw [he]
        exact hf _ ih
      have he : g u = applyAt (insert a b) := by
        funext s
        by_cases hs : a ∈ s
        · by_cases h : ∃ i ∈ b, i ∈ s <;> simp [g, applyAt, hs, h, hdup]
        · simp [g, applyAt, hs]
      exact he ▸ hgu
  have he : applyAt Finset.univ = cut n x (u x) := by
    funext s
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi⟩ := hs
      simp [applyAt, v, cut, Finset.ne_empty_of_mem hi, show ∃ i, i ∈ s from ⟨i,hi⟩]
    · simp [applyAt, cut, v, Finset.not_nonempty_iff_eq_empty.mp hs]
  unfold Rel
  exact he ▸ P_Q T x (ha _)

variable [TopologicalSpace Y] [T2Space Y]

theorem disjoint_pair {T : X ≃ₜ X} {R : Y ≃ₜ Y} {π : X → Y}
    (hf : FactorMap T R π) (h : ∀ x y, Rel T n x y → π x = π y)
    (x y : X) (hne : π x ≠ π y) :
    ∃ D : Set (Y × Y), IsClosed D ∧ (π x,π y) ∈ D ∧ (∀ z, (z,z) ∉ D) ∧
      (∀ a b, (a,b) ∈ D → (b,a) ∈ D) ∧
      ∀ a b, (a,b) ∈ D → ∀ k : ℤ, ((R ^ k) a,(R ^ k) b) ∈ D := by
  let E := closure (range fun k : ℤ => ⇑(T ^ k))
  have hmul (p) (hp : p ∈ E) (q) (hq : q ∈ E) : p ∘ q ∈ E := by
    have hc : Continuous (fun e : X → X => e ∘ q) := continuous_pi fun z => continuous_apply _
    refine closure_minimal (t := (fun e : X → X => e ∘ q) ⁻¹' E) ?_
      (isClosed_closure.preimage hc) hp
    rintro _ ⟨k,rfl⟩
    refine MapsTo.closure ?_ (show Continuous (fun e : X → X => (T ^ k) ∘ e) from
      continuous_pi (fun z => (T ^ k).continuous.comp (continuous_apply _))) hq
    rintro _ ⟨m,rfl⟩
    exact ⟨k+m,funext fun _ => (zpow_zpow_apply T _ _ _).symm⟩
  have comm (p) (hp : p ∈ E) (a b) (he : π a = π b) : π (p a) = π (p b) := by
    refine closure_minimal (t := {e : X → X | π (e a) = π (e b)}) ?_
      (isClosed_eq (hf.cont.comp (continuous_apply _)) (hf.cont.comp (continuous_apply _))) hp
    rintro _ ⟨m,rfl⟩
    change π ((T ^ m) a) = π ((T ^ m) b)
    rw [semiconj_zpow hf.intertwine, semiconj_zpow hf.intertwine, he]
  have avoid (p) (hp : p ∈ E) : π (p x) ≠ π (p y) := by
    intro he
    let : Semigroup (X → X) := { mul := fun f g => f ∘ g, mul_assoc := fun _ _ _ => rfl }
    have hcont : ∀ f : X → X, Continuous (· * f) :=
      fun f => continuous_pi fun z => continuous_apply (f z)
    let A := {e ∈ E | π (e x) = π (e y)}
    have hA : IsClosed A := isClosed_closure.inter
      (isClosed_eq (hf.cont.comp (continuous_apply _)) (hf.cont.comp (continuous_apply _)))
    obtain ⟨u,hu,hu'⟩ := exists_idempotent_in_compact_subsemigroup hcont A
      ⟨p,hp,he⟩ hA.isCompact (fun r hr s hs =>
        ⟨hmul r hr.1 s hs.1, comm _ hr.1 _ _ hs.2⟩)
    have hfix (a : X) := h _ _ (Rel.of_idempotent T u hu.1 (fun z => congrFun hu' z) a n)
    exact hne ((hfix x).trans (hu.2.trans (hfix y).symm))
  let f := fun p : X → X => (π (p x),π (p y))
  let g := fun p : X → X => (π (p y),π (p x))
  have hc : Continuous f := (hf.cont.comp (continuous_apply _)).prodMk
    (hf.cont.comp (continuous_apply _))
  have hd : Continuous g := (hf.cont.comp (continuous_apply _)).prodMk
    (hf.cont.comp (continuous_apply _))
  refine ⟨(f '' E) ∪ (g '' E), (isClosed_closure.isCompact.image hc).isClosed.union
    (isClosed_closure.isCompact.image hd).isClosed, Or.inl ⟨_,subset_closure ⟨0,rfl⟩,rfl⟩,
    ?_, ?_, ?_⟩
  · rintro z (⟨p,hp,he⟩ | ⟨p,hp,he⟩)
    · exact avoid p hp ((Prod.mk.inj he).1.trans (Prod.mk.inj he).2.symm)
    · exact avoid p hp ((Prod.mk.inj he).2.trans (Prod.mk.inj he).1.symm)
  · rintro a b (⟨p,hp,he⟩ | ⟨p,hp,he⟩)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact Or.inr ⟨_,hp,rfl⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact Or.inl ⟨_,hp,rfl⟩
  · rintro a b (⟨p,hp,he⟩ | ⟨p,hp,he⟩) k
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact Or.inl ⟨_, hmul _ (subset_closure ⟨k,rfl⟩) p hp,
        Prod.ext (semiconj_zpow hf.intertwine _ _) (semiconj_zpow hf.intertwine _ _)⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact Or.inr ⟨_, hmul _ (subset_closure ⟨k,rfl⟩) p hp,
        Prod.ext (semiconj_zpow hf.intertwine _ _) (semiconj_zpow hf.intertwine _ _)⟩

end NilBohr.Face
