module

public import NilBohr.FiberRecurrence
public import Mathlib.Topology.Algebra.Semigroup

/-!
# Minimal points in spaces of arithmetic progressions

We prove the special case of the diagonal minimality argument needed for
linear lifting. A minimal idempotent argument takes place in the compact
space of tuples of self-maps, with the topology of pointwise convergence.
No metrizability of this auxiliary semigroup is needed.
-/

@[expose] public section

namespace NilBohr.FiberRecurrence

open Set Function

variable {X ι : Type} [TopologicalSpace X]

theorem zpow_iterate (T : X ≃ₜ X) (n : ℕ) (x : X) :
    (T ^ (n : ℤ)) x = T^[n] x := by
  rw [zpow_natCast]
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Homeomorph.mul_apply, ih, iterate_succ_apply']

theorem zpow_zpow_apply (T : X ≃ₜ X) (a b : ℤ) (x : X) :
    (T ^ a) ((T ^ b) x) = (T ^ (a + b)) x := by
  rw [zpow_add, Homeomorph.mul_apply]

/-- The action by independent integer powers of the same transformation. -/
def skew (T : X ≃ₜ X) (k : ι → ℤ) : (ι → X) ≃ₜ (ι → X) :=
  Homeomorph.piCongrRight fun i => T ^ k i

theorem skew_iterate (T : X ≃ₜ X) (k : ι → ℤ) (n : ℕ) (v : ι → X) (i : ι) :
    (skew T k)^[n] v i = (T ^ (k i * (n : ℤ))) (v i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    change (T ^ k i) ((skew T k)^[n] v i) = _
    rw [ih, zpow_zpow_apply]
    push_cast
    rw [mul_add, mul_one, add_comm]

/-- A closed forward invariant set containing a positive orbit of a minimal
point contains the image of the entire minimal subsystem. -/
theorem minimal_image_subset {Z A : Type} [TopologicalSpace Z] [TopologicalSpace A]
    {R : Z → Z} (hr : ForwardMinimal R) (g : Z → A) (hg : Continuous g)
    (B : Set A) (hb : IsClosed B) (z : Z) (hz : ∀ n : ℕ, g (R^[n] z) ∈ B) :
    ∀ w, g w ∈ B := by
  intro w
  by_contra h
  obtain ⟨n, _, hn⟩ := hr z (g ⁻¹' Bᶜ) (hb.isOpen_compl.preimage hg) ⟨w, h⟩
  exact hn (hz n)

def post (T : X ≃ₜ X) : (X → X) ≃ₜ (X → X) :=
  Homeomorph.piCongrRight fun _ => T

theorem post_iterate (T : X ≃ₜ X) (n : ℕ) (f : X → X) (x : X) :
    (post T)^[n] f x = T^[n] (f x) :=
  (show Semiconj (fun g : X → X => g x) (post T) T from fun _ => rfl).iterate_right n f

variable [CompactSpace X] [T2Space X]

/-- A minimal family of pointwise limits of powers. It is closed under
postcomposition by powers of T in both directions. -/
theorem maps_family (T : X ≃ₜ X) (hm : ForwardMinimal T) (x : X) :
    ∃ L : Set (X → X), IsClosed L ∧
      L ⊆ closure (range fun n : ℕ => (post T)^[n+1] id) ∧
      (∃ u ∈ L, u x = x) ∧
      (∀ k : ℤ, ∀ f ∈ L, (fun y => (T ^ k) (f y)) ∈ L) ∧
      (∀ e ∈ L, (∀ y, e (e y) = e y) → ∀ u ∈ L, ∀ y, u (e y) = u y) := by
  obtain ⟨L, hLE, hc, ⟨f, hf⟩, R, hs, hr⟩ :=
    ClopenCorrespondence.orbit_subsystem (post T) id
  refine ⟨L, hc, hLE, ?_, ?_, ?_⟩
  · have hi : IsClosed ((fun u : X → X => u x) '' L) :=
      (hc.isCompact.image (continuous_apply x)).isClosed
    exact minimal_image_subset hm id continuous_id _ hi (f x)
      (fun n => ⟨_, (R^[n] ⟨f, hf⟩).prop, by
        change (R^[n] ⟨f, hf⟩).val x = T^[n] (f x)
        rw [hs.iterate_right n, post_iterate]⟩) x
  · intro k g hg
    cases k with
    | ofNat n =>
      have h := (R^[n] ⟨g, hg⟩).prop
      rw [hs.iterate_right n] at h
      convert h using 1
      funext y
      exact (zpow_iterate T n _).trans (post_iterate T n _ y).symm
    | negSucc n =>
      let w := R.symm^[n+1] ⟨g, hg⟩
      have hw : R^[n+1] w = ⟨g, hg⟩ :=
        (show LeftInverse R R.symm from R.apply_symm_apply).iterate (n+1) _
      have hw' : (post T)^[n+1] w.val = g := (hs.iterate_right _ w).symm.trans
        (congrArg Subtype.val hw)
      convert w.prop using 1
      funext y
      have hg' : T^[n+1] (w.val y) = g y :=
        (post_iterate T (n+1) w.val y).symm.trans (congrFun hw' y)
      rw [← hg', ← zpow_iterate, zpow_zpow_apply]
      rw [show Int.negSucc n + ((n + 1 : ℕ) : ℤ) = 0 by omega]
      rfl
  · intro e he hi u hu y
    have hc' : IsClosed {g : X → X | g (e y) = g y} :=
      isClosed_eq (continuous_apply _) (continuous_apply _)
    refine minimal_image_subset hr Subtype.val continuous_subtype_val _ hc' ⟨e, he⟩ ?_ ⟨u, hu⟩
    intro n
    rw [hs.iterate_right n]
    change (post T)^[n] e (e y) = (post T)^[n] e y
    rw [post_iterate, post_iterate, hi]

theorem forall_closed {A : Type} {B : Sort*} [TopologicalSpace A] {p : A → B → Prop}
    (hp : ∀ b : B, IsClosed {a | p a b}) : IsClosed {a | ∀ b, p a b} := by
  rw [show {a | ∀ b, p a b} = ⋂ b, {a | p a b} by ext; simp]
  exact isClosed_iInter hp

/-- Every closed set stable under diagonal shifts and the given skew shifts
and meeting the skew orbit closure of a constant contains that constant. -/
theorem recover_diagonal (T : X ≃ₜ X) (hm : ForwardMinimal T)
    (k : ι → ℤ) (x : X) (K : Set (ι → X)) (hc : IsClosed K)
    (hd : ∀ v ∈ K, (fun i => T (v i)) ∈ K)
    (hf : MapsTo (skew T k) K K)
    (hmeet : (K ∩ closure (range fun n : ℕ =>
      (skew T k)^[n + 1] (fun _ => x))).Nonempty) :
    (fun _ => x) ∈ K := by
  obtain ⟨L, hL, hLE, ⟨u, hu, hux⟩, hp, hid⟩ := maps_family T hm x
  let E := ι → X → X
  let act : E → (ι → X) → (ι → X) := fun e v i => e i (v i)
  have hact : ∀ v, Continuous (fun e => act e v) :=
    fun v => continuous_pi fun i => (continuous_apply (v i)).comp (continuous_apply i)
  let C : Set E := {e | (∀ i, e i ∈ L) ∧ ∀ v ∈ K, act e v ∈ K}
  have hC : IsClosed C :=
    (forall_closed (fun i => hL.preimage (continuous_apply i))).inter
      (forall_closed fun v => forall_closed fun _ => hc.preimage (hact v))
  have hpres : ∀ v ∈ K, (fun i => u (v i)) ∈ K := by
    intro v hv
    have h' : Continuous (fun f : X → X => fun i => f (v i)) :=
      continuous_pi fun i => continuous_apply (v i)
    refine closure_minimal (t := (fun f : X → X => fun i => f (v i)) ⁻¹' K)
      ?_ (hc.preimage h') (hLE hu)
    rintro _ ⟨n, rfl⟩
    change (fun i => (post T)^[n+1] id (v i)) ∈ K
    suffices ∀ m : ℕ, (fun i => (post T)^[m] id (v i)) ∈ K from this _
    intro m
    induction m with
    | zero => exact hv
    | succ m ih =>
      rw [iterate_succ_apply']
      exact hd _ ih
  let ev : E → (ι → X) := fun e i => e i x
  have hcEv : Continuous ev := hact (fun _ => x)
  have hmem : ∀ n : ℕ, (skew T k)^[n] (fun _ => x) ∈ ev '' C := by
    intro n
    induction n with
    | zero =>
      exact ⟨fun _ => u, ⟨fun _ => hu, hpres⟩, funext (fun _ => hux)⟩
    | succ n ih =>
      obtain ⟨e, he, heq⟩ := ih
      rw [iterate_succ_apply', ← heq]
      exact ⟨fun i y => (T ^ k i) (e i y),
        ⟨fun i => hp (k i) _ (he.1 i), fun v hv => hf (he.2 v hv)⟩, rfl⟩
  let J := C ∩ ev ⁻¹' K
  have hJ : J.Nonempty := by
    obtain ⟨z, hz, hz'⟩ := hmeet
    have hh : z ∈ ev '' C := closure_minimal (by
      rintro _ ⟨n, rfl⟩
      exact hmem (n+1)) (hC.isCompact.image hcEv).isClosed hz'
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
    refine ⟨⟨?_, fun v hv => he.1.2 _ (hff.1.2 v hv)⟩, he.1.2 _ hff.2⟩
    intro i
    have hh : Continuous (fun p : X → X => fun y => p (f i y)) :=
      continuous_pi fun y => continuous_apply (f i y)
    refine closure_minimal (t := (fun p : X → X => fun y => p (f i y)) ⁻¹' L)
      ?_ (hL.preimage hh) (hLE (he.1.1 i))
    rintro _ ⟨n, rfl⟩
    change (fun y => (post T)^[n+1] id (f i y)) ∈ L
    convert hp ((n+1 : ℕ) : ℤ) (f i) (hff.1.1 i) using 1
    funext y
    rw [post_iterate, zpow_iterate, id_eq]
  obtain ⟨e, he, hi⟩ := exists_idempotent_in_compact_subsemigroup hcont J hJ
    (hC.inter (hc.preimage hcEv)).isCompact hmul
  have hdiag : (fun i => u (ev e i)) = (fun _ => x) := by
    funext i
    exact (hid _ (he.1.1 i) (fun y => congrFun (congrFun hi i) y) _ hu x).trans hux
  exact hdiag ▸ hpres _ he.2

/-- A diagonal point is approximated by minimal skew systems in every
closed set containing it and stable under skew and diagonal shifts. -/
theorem approximate_diagonal (T : X ≃ₜ X) (hm : ForwardMinimal T)
    (k : ι → ℤ) (x : X) (P : Set (ι → X)) (hp : IsClosed P)
    (hx : (fun _ => x) ∈ P) (hd : ∀ v ∈ P, (fun i => T (v i)) ∈ P)
    (hf : MapsTo (skew T k) P P)
    (W : Set (ι → X)) (hw : IsOpen W) (hxw : (fun _ => x) ∈ W) :
    ∃ M : Set (ι → X), IsClosed M ∧ ∃ R : M ≃ₜ M, ForwardMinimal R ∧
      ∃ g : M → ι → X, Continuous g ∧ Semiconj g R (skew T k) ∧
        (∀ z, g z ∈ P) ∧ ∃ z, g z ∈ W := by
  let F := skew T k
  let D : (ι → X) → (ι → X) := fun v i => T (v i)
  have hD : Continuous D := continuous_pi fun i => T.continuous.comp (continuous_apply i)
  have hDP : MapsTo D P P := fun v hv => hd v hv
  have hcomm : Function.Commute F D := by
    intro v
    funext i
    change (T ^ k i) (T (v i)) = T ((T ^ k i) (v i))
    rw [← Homeomorph.mul_apply, ← Homeomorph.mul_apply,
      (Commute.refl T).zpow_left (k i) |>.eq]
  obtain ⟨M, hM, hc, ⟨z, hz⟩, R, hs, hr⟩ :=
    ClopenCorrespondence.orbit_subsystem F (fun _ => x)
  have hMP : M ⊆ P := hM.trans (closure_minimal (by
    rintro _ ⟨n, rfl⟩
    exact hf.iterate _ hx) hp)
  let K := {v : ι → X | ∃ n : ℕ, ∃ w ∈ M, D^[n] w = v}
  have hDK : MapsTo D K K := by
    rintro _ ⟨n, w, hw, rfl⟩
    exact ⟨n+1, w, hw, iterate_succ_apply' D n w⟩
  have hFK : MapsTo F K K := by
    rintro _ ⟨n, w, hw, rfl⟩
    have hFw : F w ∈ M := (show F w = (R ⟨w, hw⟩).val from (hs ⟨w, hw⟩).symm) ▸
      (R ⟨w, hw⟩).prop
    exact ⟨n, F w, hFw, (hcomm.iterate_right n w).symm⟩
  have hx' : (fun _ => x) ∈ closure K := recover_diagonal T hm k x _
    isClosed_closure (fun _ hv => hDK.closure hD hv) (hFK.closure F.continuous)
    ⟨z, subset_closure ⟨0, z, hz, rfl⟩, hM hz⟩
  obtain ⟨_, hv, n, w, hw', rfl⟩ := mem_closure_iff.mp hx' W hw hxw
  refine ⟨M, hc, R, hr, fun y => D^[n] y.val,
    (hD.iterate n).comp continuous_subtype_val, ?_,
    fun y => hDP.iterate n (hMP y.prop), ⟨⟨w, hw'⟩, hv⟩⟩
  intro y
  change D^[n] (R y).val = F (D^[n] y.val)
  rw [hs y]
  exact (hcomm.iterate_right n y.val).symm

end NilBohr.FiberRecurrence
