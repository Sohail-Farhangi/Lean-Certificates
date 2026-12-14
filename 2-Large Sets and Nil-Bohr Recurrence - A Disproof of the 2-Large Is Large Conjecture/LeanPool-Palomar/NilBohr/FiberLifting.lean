module

public import NilBohr.MinimalPoints
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Ring

/-!
# From recurrence of pairs to linear lifting

We adapt the coordinate replacement argument of Glasner, Huang, Shao,
Weiss and Ye (arXiv:2006.12385, §4). The factor need not be open. We
require the common factor point to lie in the interiors of the images.
For the coordinate being changed we subtract its slope from every slope,
so that the action fixes this coordinate. Minimality fixes its value
throughout the auxiliary minimal system. Clearing denominators turns a
multiple return there into an ordinary progression in the original slopes.
-/

@[expose] public section

namespace NilBohr.FiberRecurrence

open Function Set TopologicalSpace

variable {X Y ι : Type} [TopologicalSpace X]

private def shift (T : X ≃ₜ X) (p : ι → ℕ) (n : ℕ) (v : ι → X) : ι → X :=
  fun i => T^[p i * n] (v i)

private theorem shift_continuous (T : X ≃ₜ X) (p : ι → ℕ) (n : ℕ) :
    Continuous (shift T p n) :=
  continuous_pi fun i => (T.continuous.iterate _).comp (continuous_apply i)

private def progressions (T : X ≃ₜ X) (p : ι → ℕ) : Set (ι → X) :=
  {v | ∃ t : ℕ, ∃ x : X, ∀ i, v i = T^[p i * t] x}

private theorem shift_preserves (T : X ≃ₜ X) (p : ι → ℕ) (n : ℕ) :
    MapsTo (shift T p n) (closure (progressions T p)) (closure (progressions T p)) := by
  apply MapsTo.closure _ (shift_continuous T p n)
  rintro v ⟨t, x, hv⟩
  refine ⟨n+t, x, ?_⟩
  intro i
  unfold shift
  rw [hv, ← iterate_add_apply, Nat.mul_add]

private theorem shift_commutes (T : X ≃ₜ X) (p : ι → ℕ) (n : ℕ) (k : ι → ℤ) :
    Function.Commute (shift T p n) (skew T k) := by
  intro v
  funext i
  change T^[p i * n] ((T ^ k i) (v i)) = (T ^ k i) (T^[p i * n] (v i))
  rw [← zpow_iterate, ← zpow_iterate, zpow_zpow_apply, zpow_zpow_apply, add_comm]

private theorem skew_preserves (T : X ≃ₜ X) (p : ι → ℕ) (a : ι) :
    MapsTo (skew T (fun i => (p i : ℤ) - p a)) (closure (progressions T p))
      (closure (progressions T p)) := by
  apply MapsTo.closure _ (skew T _).continuous
  rintro v ⟨t, x, hv⟩
  refine ⟨t + 1, (T ^ (-(p a : ℤ))) x, ?_⟩
  intro i
  change (T ^ ((p i : ℤ) - p a)) (v i) = _
  rw [hv, ← zpow_iterate, ← zpow_iterate, zpow_zpow_apply, zpow_zpow_apply]
  congr 2
  push_cast
  ring

private theorem diagonal_preserves (T : X ≃ₜ X) (p : ι → ℕ) :
    MapsTo (fun v : ι → X => fun i => T (v i)) (closure (progressions T p))
      (closure (progressions T p)) := by
  apply MapsTo.closure _ (continuous_pi fun i => T.continuous.comp (continuous_apply i))
  rintro v ⟨t, x, hv⟩
  refine ⟨t, T x, ?_⟩
  intro i
  change T (v i) = T^[p i*t] (T x)
  rw [hv, ← iterate_succ_apply' T, iterate_succ_apply]

variable [Fintype ι]

/-- Choose times in a multiple return window for all coordinates other
than the frozen one. Negative offsets are accommodated by centering
the window at B. -/
private theorem clear_denominators (p : ι → ℕ) (hp : Injective p) (a : ι) :
    ∃ L : ℕ, 0 < L ∧ ∃ B : ℕ, ∀ i, i ≠ a → ∃ j : ℕ, j ≤ 2*B ∧
      ((p i : ℤ) - p a) * j = p i * (L : ℤ) + ((p i : ℤ) - p a) * B := by
  classical
  let f : ι → ℤ := fun i => if i = a then 1 else (p i : ℤ) - p a
  let L := (∏ i, f i).natAbs
  have hf (i : ι) : f i ≠ 0 := by
    unfold f
    split
    · exact one_ne_zero
    · exact sub_ne_zero.mpr (by exact_mod_cast (hp.ne ‹i ≠ a›))
  have hL : 0 < L := Int.natAbs_pos.mpr
    (Finset.prod_ne_zero_iff.mpr (fun i _ => hf i))
  have hdiv (i : ι) : f i ∣ (p i : ℤ) * L :=
    dvd_mul_of_dvd_right (Int.dvd_natAbs.mpr (Finset.dvd_prod_of_mem f
      (Finset.mem_univ i))) _
  choose b hb using hdiv
  let B := Finset.univ.sup (fun i => (b i).natAbs)
  refine ⟨L, hL, B, ?_⟩
  intro i hi
  have hbi : (b i).natAbs ≤ B := Finset.le_sup (f := fun i => (b i).natAbs)
    (Finset.mem_univ i)
  refine ⟨(b i + B).toNat, by omega, ?_⟩
  have he := hb i
  simp only [f, hi, ↓reduceIte] at he
  rw [Int.toNat_of_nonneg (by omega), mul_add, he]

private def box (V : ι → Set X) : Set (ι → X) :=
  ⋂ i, (fun v : ι → X => v i) ⁻¹' V i

private theorem open_box (V : ι → Set X) (ho : ∀ i, IsOpen (V i)) :
    IsOpen (box V) :=
  isOpen_iInter_of_finite fun i => (ho i).preimage (continuous_apply i)

variable [CompactSpace X] [MetrizableSpace X]

/-- Realize the current finite list of tests on a minimal system in
the progression closure, so that its action fixes coordinate a. -/
private theorem frozen_system (T : X ≃ₜ X) (hm : ForwardMinimal T)
    (p : ι → ℕ) (a : ι) (V : ι → Set X) (ho : ∀ i, IsOpen (V i))
    (t : ℕ) (x : X) (hx : ∀ i, T^[p i*t] x ∈ V i) :
    ∃ M : Set (ι → X), IsClosed M ∧ ∃ R : M ≃ₜ M, ForwardMinimal R ∧
      ∃ g : M → ι → X, Continuous g ∧
        Semiconj g R (skew T (fun i => (p i : ℤ) - p a)) ∧
        (∀ z, g z ∈ closure (progressions T p)) ∧
        ∃ z, g z ∈ box V ∧ ∀ w, g w a = g z a := by
  let k : ι → ℤ := fun i => (p i : ℤ) - p a
  have hdiag : (fun _ : ι => x) ∈ closure (progressions T p) :=
    subset_closure ⟨0, x, by intro i; simp⟩
  obtain ⟨M, hc, R, hr, f, hf, hsemi, hfP, z, hz⟩ := approximate_diagonal T hm k x
    _ isClosed_closure hdiag (fun _ hv => diagonal_preserves T p hv) (skew_preserves T p a)
    (shift T p t ⁻¹' box V) ((open_box V ho).preimage (shift_continuous _ _ _))
    (mem_iInter.mpr hx)
  let g := shift T p t ∘ f
  have hg : Continuous g := (shift_continuous _ _ _).comp hf
  have hs : Semiconj g R (skew T k) :=
    fun u => (congrArg (shift T p t) (hsemi u)).trans (shift_commutes T p t k _)
  refine ⟨M, hc, R, hr, g, hg, hs, fun w => shift_preserves T p t (hfP w), z, hz, ?_⟩
  refine minimal_image_subset hr (fun w => g w a) ((continuous_apply a).comp hg)
    {g z a} isClosed_singleton z ?_
  intro n
  change g (R^[n] z) a = g z a
  rw [hs.iterate_right n, skew_iterate]
  simp [k]

private theorem replace_coordinate {T : X ≃ₜ X} {π : X → Y}
    (h : FiberRecurrence T π) (hm : ForwardMinimal T)
    (p : ι → ℕ) (hp : Injective p) (a : ι) (hpa : 0 < p a)
    (V W : ι → Set X) (hV : ∀ i, IsOpen (V i)) (hW : ∀ i, IsOpen (W i))
    (he : ∀ i, i ≠ a → W i = V i)
    (hl : ∀ x ∈ V a, ∃ y ∈ W a, π x = π y)
    (t : ℕ) (x : X) (hx : ∀ i, T^[p i*t] x ∈ V i) :
    ∃ s : ℕ, ∃ y : X, ∀ i, T^[p i*s] y ∈ W i := by
  obtain ⟨M, hc, R, hr, g, hg, hs, hgP, z, hz, hfix⟩ :=
    frozen_system T hm p a V hV t x hx
  let : CompactSpace M := isCompact_iff_compactSpace.mp hc.isCompact
  obtain ⟨L, hL, B, hB⟩ := clear_denominators p hp a
  obtain ⟨y, hy, heq⟩ := hl (g z a) (mem_iInter.mp hz a)
  obtain ⟨n, ⟨_, w, hw⟩, hn⟩ := h _ y heq _ (hW a) hy (p a * L) (Nat.mul_pos hpa hL)
    M R hr (g ⁻¹' box V) ((open_box _ hV).preimage hg) ⟨z, hz⟩ (2*B)
  let v := g (R^[B*n] w)
  have htarget : shift T p (L*n) v ∈ box W := by
    apply mem_iInter.mpr
    intro i
    change T^[p i*(L*n)] (v i) ∈ W i
    by_cases hi : i = a
    · subst i
      unfold v
      rwa [hfix, ← Nat.mul_assoc]
    obtain ⟨j, hj, heq'⟩ := hB i hi
    have hmatch : T^[p i*(L*n)] (v i) = g (R^[j*n] w) i := by
      unfold v
      rw [hs.iterate_right (B*n), hs.iterate_right (j*n), skew_iterate, skew_iterate,
        ← zpow_iterate, zpow_zpow_apply]
      congr 2
      push_cast
      rw [← mul_assoc _ (j : ℤ), heq', add_mul]
      ring
    rw [hmatch, he i hi]
    exact mem_iInter.mp (show g (R^[j*n] w) ∈ box V from hw j hj) i
  have hcl := shift_preserves T p (L*n) (hgP (R^[B*n] w))
  obtain ⟨u, hu, s, y, hy⟩ := mem_closure_iff.mp hcl (box W) (open_box _ hW) htarget
  exact ⟨s, y, fun i => hy i ▸ (show u i ∈ W i from mem_iInter.mp hu i)⟩

/-- Pairwise recurrence along fibers suffices for simultaneous open-set
lifting of every finite list of distinct linear polynomials. -/
theorem linearLifting [TopologicalSpace Y] {T : X ≃ₜ X} {π : X → Y}
    (h : FiberRecurrence T π) (hm : ForwardMinimal T)
    (hc : Continuous π) (hs : Surjective π) : LinearLifting T π := by
  classical
  intro ι _ p hp V ho hcommon
  obtain ⟨y, hy⟩ := hcommon
  obtain ⟨x₀, rfl⟩ := hs y
  let q := fun i => p i + 1
  have hq : Injective q := fun _ _ he => hp (Nat.add_right_cancel he)
  let W := ⋂ i, π ⁻¹' interior (π '' V i)
  have hW : IsOpen W :=
    isOpen_iInter_of_finite fun _ => isOpen_interior.preimage hc
  let B := fun (s : Finset ι) i => if i ∈ s then V i else W
  have hB (s : Finset ι) (i : ι) : IsOpen (B s i) := by
    unfold B
    split
    · exact ho i
    · exact hW
  have haux (s : Finset ι) : ∃ t : ℕ, ∃ x : X, ∀ i, T^[q i*t] x ∈ B s i := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, x₀, ?_⟩
      intro i
      simpa [B] using (show x₀ ∈ W from mem_iInter.mpr hy)
    | @insert a s ha ih =>
      obtain ⟨t, x, hx⟩ := ih
      refine replace_coordinate h hm q hq a (Nat.succ_pos _) _ _ (hB s) (hB (insert a s))
        ?_ ?_ t x hx
      · intro i hi
        simp [B, hi]
      · intro z hz
        simp only [B, ha, ↓reduceIte, Finset.mem_insert_self] at hz ⊢
        obtain ⟨w, hw, he⟩ := interior_subset
          (show π z ∈ interior (π '' V a) from mem_iInter.mp hz a)
        exact ⟨w, hw, he.symm⟩
  obtain ⟨t, x, hx⟩ := haux Finset.univ
  refine ⟨t, T^[t] x, ?_⟩
  intro i
  simpa [B, q, Nat.succ_mul, iterate_add_apply] using hx i

end NilBohr.FiberRecurrence
