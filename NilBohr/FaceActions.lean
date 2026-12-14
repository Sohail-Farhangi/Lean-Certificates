module

public import NilBohr.FaceIdeal

/-!
# Minimality for the face and cube groups

Following the enveloping semigroup argument of Glasner and the proof of
Shao and Ye (arXiv:1007.0189), we work directly with compact families
of maps. The empty vertex is fixed by the face group.
-/

@[expose] public section

namespace NilBohr.Face

open Set Function FiberRecurrence

variable {X ι W : Type} [TopologicalSpace X]

def mapAt (S : Set ι) [DecidablePred (· ∈ S)] (e : ι → X → X) (v : ι → X) : ι → X :=
  fun i => if i ∈ S then e i (v i) else v i

theorem mapAt_cont (S : Set ι) [DecidablePred (· ∈ S)] (v : ι → X) :
    Continuous (fun e => mapAt S e v) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ S
  · simpa [mapAt, hi] using
      (show Continuous (fun e : ι → X → X => e i (v i)) from
        (continuous_apply _).comp (continuous_apply _))
  · simp [mapAt, hi]
    exact continuous_const

variable [CompactSpace X] [T2Space X]

theorem recover (T : X ≃ₜ X) (hm : ForwardMinimal T)
    (S : Set ι) [DecidablePred (· ∈ S)] (k : W → ι → ℤ) (x : X)
    (k0 : ∀ w i, i ∉ S → k w i = 0)
    (K : Set (ι → X)) (hc : IsClosed K)
    (hd : ∀ u ∈ closure (range fun n : ℕ => (post T)^[n+1] id),
      u x = x → (∀ y, u (u y) = u y) → ∀ v ∈ K, mapAt S (fun _ => u) v ∈ K)
    (hf : ∀ w, MapsTo (skew T (k w)) K K)
    (hmeet : (K ∩ closure (range fun w => skew T (k w) (fun _ => x))).Nonempty) :
    (fun _ => x) ∈ K := by
  obtain ⟨L, hL, hLE, ⟨u₀, hu₀, hux₀⟩, hp, hid⟩ := maps_family T hm x
  have compL (g) (hg : g ∈ L) (f) (hf : f ∈ L) : (fun y => g (f y)) ∈ L := by
    have hh : Continuous (fun p : X → X => fun y => p (f y)) :=
      continuous_pi fun y => continuous_apply (f y)
    refine closure_minimal (t := (fun p : X → X => fun y => p (f y)) ⁻¹' L)
      ?_ (hL.preimage hh) (hLE hg)
    rintro _ ⟨n, rfl⟩
    change (fun y => (post T)^[n+1] id (f y)) ∈ L
    convert hp ((n+1 : ℕ) : ℤ) f hf using 1
    funext y
    rw [post_iterate, FiberRecurrence.zpow_iterate, id_eq]
  have hU : ∃ u ∈ L, u x = x ∧ ∀ y, u (u y) = u y := by
    let : Semigroup (X → X) :=
      { mul := fun f g => f ∘ g
        mul_assoc := fun _ _ _ => rfl }
    have hcont : ∀ f : X → X, Continuous (· * f) :=
      fun f => continuous_pi fun y => continuous_apply (f y)
    let A := {e ∈ L | e x = x}
    have hA : IsClosed A := hL.inter (isClosed_eq (continuous_apply _) continuous_const)
    obtain ⟨e, he, hi⟩ := exists_idempotent_in_compact_subsemigroup hcont A
      ⟨u₀, hu₀, hux₀⟩ hA.isCompact (by
        intro e he f hff
        exact ⟨compL _ he.1 _ hff.1, show e (f x) = x by rw [hff.2, he.2]⟩)
    exact ⟨e, he.1, he.2, fun y => congrFun hi y⟩
  obtain ⟨u, hu, hux, hu'⟩ := hU
  have hpres := hd u (hLE hu) hux hu'
  let E := ι → X → X
  let act : E → (ι → X) → (ι → X) := mapAt S
  have hact : ∀ v, Continuous (fun e => act e v) := mapAt_cont S
  let C : Set E := {e | (∀ i, e i ∈ L) ∧ ∀ v ∈ K, act e v ∈ K}
  have hC : IsClosed C :=
    (forall_closed (fun i => hL.preimage (continuous_apply i))).inter
      (forall_closed fun v => forall_closed fun _ => hc.preimage (hact v))
  let ev : E → (ι → X) := fun e => act e (fun _ => x)
  have hcEv : Continuous ev := hact (fun _ => x)
  have hmem : ∀ w, skew T (k w) (fun _ => x) ∈ ev '' C := by
    intro w
    let e := fun i y => (T ^ k w i) (u y)
    have he (v : ι → X) : act e v = skew T (k w) (mapAt S (fun _ => u) v) := by
      funext i
      change (if i ∈ S then e i (v i) else v i) =
        (T ^ k w i) (if i ∈ S then u (v i) else v i)
      split
      · rfl
      · rw [k0 w i ‹_›]
        rfl
    refine ⟨e, ⟨fun i => hp _ _ hu, fun v hv => (he v).symm ▸ hf w (hpres v hv)⟩, ?_⟩
    unfold ev
    rw [he]
    congr 1
    funext i
    simp [mapAt, hux]
  let J := C ∩ ev ⁻¹' K
  have hJ : J.Nonempty := by
    obtain ⟨z, hz, hz'⟩ := hmeet
    have hh : z ∈ ev '' C := closure_minimal (by
      rintro _ ⟨w, rfl⟩
      exact hmem w) (hC.isCompact.image hcEv).isClosed hz'
    obtain ⟨e, he, rfl⟩ := hh
    exact ⟨e, he, hz⟩
  let : Semigroup E :=
    { mul := fun e f i y => e i (f i y)
      mul_assoc := fun _ _ _ => rfl }
  have hcont : ∀ f : E, Continuous (· * f) := fun f =>
    continuous_pi fun i => continuous_pi fun y =>
      (continuous_apply (f i y)).comp (continuous_apply i)
  have hmul : ∀ e ∈ J, ∀ f ∈ J, e * f ∈ J := by
    intro e he f hff
    have hact' (v) : act (e*f) v = act e (act f v) := by
      funext i
      simp only [act, mapAt]
      split <;> rfl
    refine ⟨⟨fun i => compL _ (he.1.1 i) _ (hff.1.1 i), ?_⟩, ?_⟩
    · intro v hv
      rw [hact']
      exact he.1.2 _ (hff.1.2 v hv)
    · change act (e*f) _ ∈ K
      rw [hact']
      exact he.1.2 _ hff.2
  obtain ⟨e, he, hi⟩ := exists_idempotent_in_compact_subsemigroup hcont J hJ
    (hC.inter (hc.preimage hcEv)).isCompact hmul
  have hdiag : mapAt S (fun _ => u) (ev e) = (fun _ => x) := by
    funext i
    simp only [mapAt, ev, act]
    split
    · exact (hid _ (he.1.1 i) (fun y => congrFun (congrFun hi i) y) _ hu x).trans hux
    · rfl
  exact hdiag ▸ hpres _ he.2

abbrev Cube (ι X : Type) := Finset ι → X

def face (T : X ≃ₜ X) (w : ι → ℤ) : Cube ι X ≃ₜ Cube ι X :=
  skew T (fun s => ∑ i ∈ s, w i)

def diag (T : X ≃ₜ X) (n : ℤ) : Cube ι X ≃ₜ Cube ι X :=
  skew T (fun _ => n)

def P (T : X ≃ₜ X) (ι : Type) (x : X) : Set (Cube ι X) :=
  closure (range fun w => face T w (fun _ => x))

def Q (T : X ≃ₜ X) (ι : Type) : Set (Cube ι X) :=
  closure {z | ∃ w : ι → ℤ, ∃ x : X, z = face T w (fun _ => x)}

omit [CompactSpace X] [T2Space X] in
theorem shift_add (T : X ≃ₜ X) (w v : ι → ℤ) (a : Cube ι X) :
    face T w (face T v a) = face T (w+v) a := by
  funext s
  change (T ^ (∑ i ∈ s, w i)) ((T ^ (∑ i ∈ s, v i)) (a s)) = (T ^ (∑ i ∈ s, (w+v) i)) (a s)
  simp only [zpow_zpow_apply, Pi.add_apply, Finset.sum_add_distrib]

omit [CompactSpace X] [T2Space X] in
theorem diag_comm (T : X ≃ₜ X) (w : ι → ℤ) (n : ℤ) (a : Cube ι X) :
    diag T n (face T w a) = face T w (diag T n a) := by
  funext s
  change (T ^ n) ((T ^ (∑ i ∈ s, w i)) (a s)) = (T ^ (∑ i ∈ s, w i)) ((T ^ n) (a s))
  rw [zpow_zpow_apply, zpow_zpow_apply, add_comm]

omit [CompactSpace X] [T2Space X] in
theorem face_preserves (T : X ≃ₜ X) (w : ι → ℤ) (x : X) :
    MapsTo (face T w) (P T ι x) (P T ι x) := by
  apply MapsTo.closure _ (face T w).continuous
  rintro _ ⟨v, rfl⟩
  exact ⟨w+v, (shift_add T w v _).symm⟩

omit [CompactSpace X] [T2Space X] in
theorem face_Q (T : X ≃ₜ X) (w : ι → ℤ) :
    MapsTo (face T w) (Q T ι) (Q T ι) := by
  apply MapsTo.closure _ (face T w).continuous
  rintro _ ⟨v, x, rfl⟩
  exact ⟨w+v, x, shift_add T w v _⟩

omit [CompactSpace X] [T2Space X] in
theorem diag_Q (T : X ≃ₜ X) (n : ℤ) :
    MapsTo (diag T n) (Q T ι) (Q T ι) := by
  apply MapsTo.closure _ (diag T n).continuous
  rintro _ ⟨v, x, rfl⟩
  exact ⟨v, (T ^ n) x, diag_comm T v n _⟩

omit [CompactSpace X] [T2Space X] in
theorem face_zero (T : X ≃ₜ X) (v : Cube ι X) : face T 0 v = v := by
  funext s
  change (T ^ (∑ i ∈ s, (0 : ι → ℤ) i)) (v s) = _
  simp

omit [CompactSpace X] [T2Space X] in
theorem constant_P (T : X ≃ₜ X) (x : X) : (fun _ => x) ∈ P T ι x :=
  subset_closure ⟨0, face_zero _ _⟩

omit [CompactSpace X] [T2Space X] in
theorem constant_Q (T : X ≃ₜ X) (x : X) : (fun _ => x) ∈ Q T ι :=
  subset_closure ⟨0, x, (face_zero _ _).symm⟩

set_option maxHeartbeats 600000 in
theorem face_minimal [Fintype ι] (T : X ≃ₜ X) (hm : ForwardMinimal T)
    (x : X) (K : Set (Cube ι X)) (hc : IsClosed K)
    (hf : ∀ w : ι → ℤ, MapsTo (face T w) K K) (hmeet : (K ∩ P T ι x).Nonempty) :
    (fun _ => x) ∈ K := by
  classical
  refine recover T hm {s : Finset ι | s.Nonempty} (fun (w : ι → ℤ) s => ∑ i ∈ s, w i) x ?_
    K hc ?_ hf hmeet
  · intro w i hi
    change ¬ i.Nonempty at hi
    simp [Finset.not_nonempty_iff_eq_empty.mp hi]
  intro u hu _ hdup v hv
  let applyAt (b : Finset ι) : Cube ι X :=
    fun s => if ∃ i ∈ b, i ∈ s then u (v s) else v s
  have ha : ∀ b, applyAt b ∈ K := by
    intro b
    induction b using Finset.induction_on with
    | empty => simpa [applyAt] using hv
    | @insert a b _ ih =>
      let g := fun f : X → X => fun s : Finset ι =>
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
        rintro _ ⟨n, rfl⟩
        change g _ ∈ K
        have he : g ((post T)^[n+1] id) =
            face T (fun i => if a = i then ((n+1 : ℕ) : ℤ) else 0) (applyAt b) := by
          funext s
          change (if a ∈ s then _ else _) =
            (T ^ (∑ i ∈ s, if a = i then ((n+1 : ℕ) : ℤ) else 0)) (applyAt b s)
          by_cases hs : a ∈ s <;>
            simp only [hs, Finset.sum_ite_eq, ↓reduceIte, post_iterate,
              FiberRecurrence.zpow_iterate, id_eq, zpow_zero, Homeomorph.one_apply]
        rw [he]
        exact hf _ ih
      have he : g u = applyAt (insert a b) := by
        funext s
        by_cases hs : a ∈ s
        · by_cases h : ∃ i ∈ b, i ∈ s <;> simp [g, applyAt, hs, h, hdup]
        · simp [g, applyAt, hs]
      exact he ▸ hgu
  have he : applyAt Finset.univ = mapAt {s : Finset ι | s.Nonempty} (fun _ => u) v := by
    funext s
    simp [applyAt, mapAt, Finset.Nonempty]
    split <;> simp_all only [↓reduceIte]
  exact he ▸ ha _

theorem cube_minimal (T : X ≃ₜ X) (hm : ForwardMinimal T)
    (K : Set (Cube ι X)) (hc : IsClosed K)
    (hf : ∀ w : ι → ℤ, MapsTo (face T w) K K)
    (hd : ∀ n : ℤ, MapsTo (diag T n) K K)
    (hkn : K.Nonempty) (hk : K ⊆ Q T ι) : Q T ι ⊆ K := by
  obtain ⟨z, hz⟩ := hkn
  let x := z ∅
  let k := fun (a : (ι → ℤ) × ℤ) (s : Finset ι) => (∑ i ∈ s, a.1 i) + a.2
  have he (a : (ι → ℤ) × ℤ) (v : Cube ι X) :
      skew T (k a) v = face T a.1 (diag T a.2 v) := by
    funext s
    exact (zpow_zpow_apply T _ _ _).symm
  have hD (y : X) (B : Set (Cube ι X)) (hb : IsClosed B)
      (hbx : ∀ n : ℕ, (fun _ => T^[n] x) ∈ B) : (fun _ => y) ∈ B :=
    minimal_image_subset hm (fun a => fun _ => a) (continuous_pi fun _ => continuous_id)
      _ hb x hbx y
  have hmeet : z ∈ closure (range fun w => skew T (k w) (fun _ => x)) := by
    refine closure_minimal ?_ isClosed_closure (hk hz)
    rintro _ ⟨w, y, rfl⟩
    refine hD y ((face T w) ⁻¹' _) (isClosed_closure.preimage (face T w).continuous) ?_
    intro n
    change face T w (fun _ => T^[n] x) ∈ closure (range fun w => skew T (k w) (fun _ => x))
    refine subset_closure ⟨(w,n), ?_⟩
    refine (he (w,n) _).trans ?_
    exact congrArg (face T w) (funext fun _ => FiberRecurrence.zpow_iterate T n x)
  have hx : (fun _ => x) ∈ K := by
    refine recover T hm univ k x (by simp) K hc ?_ ?_ ⟨z,hz,hmeet⟩
    · intro u hu _ _ v hv
      have h' : Continuous (fun f : X → X => fun i => f (v i)) :=
        continuous_pi fun i => continuous_apply (v i)
      change mapAt univ (fun _ => u) v ∈ K
      rw [show mapAt univ (fun _ => u) v = (fun i => u (v i)) by
        funext i; simp [mapAt]]
      refine closure_minimal (t := (fun f : X → X => fun i => f (v i)) ⁻¹' K)
        ?_ (hc.preimage h') hu
      rintro _ ⟨n, rfl⟩
      change (fun i => (post T)^[n+1] id (v i)) ∈ K
      convert hd ((n+1 : ℕ) : ℤ) hv using 1
      funext i
      exact (post_iterate T _ _ _).trans (FiberRecurrence.zpow_iterate T _ _).symm
    · intro w v hv
      rw [he]
      exact hf _ (hd _ hv)
  apply closure_minimal _ hc
  rintro _ ⟨w, y, rfl⟩
  apply hf
  refine hD y K hc ?_
  intro n
  convert hd n hx using 1
  exact funext fun _ => (FiberRecurrence.zpow_iterate T n x).symm

end NilBohr.Face
