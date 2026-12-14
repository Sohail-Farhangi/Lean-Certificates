module

public import NilBohr.ClopenDefinitions
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Order
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Order.Zorn

/-!
# Proposition 4.4 of Alweiss and Farhangi, arXiv:2610.16605v4

A finite clopen cover of a compact metrizable minimal system gives a coloring
along an orbit. For the converse, pass to a minimal subsystem of a two-sided
shift. An open cylinder witnessing a multiple return there also meets the
original positive orbit, recovering a progression of positive integers.
-/

@[expose] public section

namespace NilBohr

open Set Function

/-- Agreement of the orbit convention with the intersection of images in §4.1. -/
theorem multipleReturns_iff_image_intersection {X : Type*} [TopologicalSpace X]
    (T : X ≃ₜ X) (U : Set X) (ℓ d : ℕ) :
    d ∈ multipleReturns T U ℓ ↔
      0 < d ∧ (⋂ j ∈ Finset.range (ℓ + 1), (T : X → X)^[j*d] '' U).Nonempty := by
  constructor
  · rintro ⟨hd, x, hx⟩
    refine ⟨hd, T^[ℓ * d] x, mem_iInter₂.mpr ?_⟩
    intro j hj
    have hj' : j ≤ ℓ := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    refine ⟨T^[(ℓ - j) * d] x, hx _ (Nat.sub_le _ _), ?_⟩
    rw [← iterate_add_apply, ← Nat.add_mul, Nat.add_sub_of_le hj']
  · rintro ⟨hd, y, hy⟩
    obtain ⟨x, _, hxy⟩ := mem_iInter₂.mp hy ℓ (Finset.mem_range.mpr (Nat.lt_succ_self _))
    refine ⟨hd, x, ?_⟩
    intro j hj
    obtain ⟨z, hz, hzy⟩ := mem_iInter₂.mp hy (ℓ - j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _)))
    have heq : T^[j * d] x = z := by
      apply T.injective.iterate ((ℓ - j) * d)
      rw [← iterate_add_apply, ← Nat.add_mul, Nat.sub_add_cancel hj, hxy, hzy]
    exact heq.symm ▸ hz

namespace ClopenCorrespondence

variable {X : Type*} [TopologicalSpace X]

/-- The closure of the strictly positive orbit is nonempty and forward invariant. -/
theorem positive_orbit_invariant (T : X ≃ₜ X) (x : X) :
    MapsTo T (closure (range fun n : ℕ => T^[n + 1] x))
      (closure (range fun n : ℕ => T^[n + 1] x)) := by
  apply MapsTo.closure _ T.continuous
  rintro _ ⟨n, rfl⟩
  exact ⟨n + 1, iterate_succ_apply' T (n + 1) x⟩

/-- A compact invariant set contains a minimal closed forward-invariant subset. -/
theorem minimal_closed_subset [CompactSpace X] (T : X ≃ₜ X) (K : Set X)
    (hc : IsClosed K) (hne : K.Nonempty) (hm : MapsTo T K K) :
    ∃ M : Set X, M ⊆ K ∧ IsClosed M ∧ M.Nonempty ∧ MapsTo T M M ∧
      ∀ L : Set X, IsClosed L → L.Nonempty → MapsTo T L L → L ⊆ M → L = M := by
  let family := {L : Set X | IsClosed L ∧ L.Nonempty ∧ MapsTo T L L}
  have hchain : ∀ c ⊆ family, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ L ∈ family, ∀ B ∈ c, L ⊆ B := by
    intro c hsub hchain hne'
    let : Nonempty c := hne'.coe_sort
    refine ⟨⋂₀ c, ⟨isClosed_sInter (fun _ ht => (hsub ht).1), ?_, ?_⟩,
      fun _ ht => sInter_subset_of_mem ht⟩
    · have hdir : DirectedOn (· ⊇ ·) c := by
        intro A hA B hB
        by_cases h : A = B
        · subst B
          exact ⟨A, hA, Subset.rfl, Subset.rfl⟩
        rcases hchain hA hB h with h | h
        · exact ⟨A, hA, Subset.rfl, h⟩
        · exact ⟨B, hB, h, Subset.rfl⟩
      exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        hdir (fun _ ht => (hsub ht).2.1)
        (fun _ ht => (hsub ht).1.isCompact) (fun _ ht => (hsub ht).1)
    · intro x hx
      exact mem_sInter.mpr fun L hL => (hsub hL).2.2 (mem_sInter.mp hx L hL)
  obtain ⟨M, hMK, hM⟩ := zorn_superset_nonempty family hchain K ⟨hc, hne, hm⟩
  exact ⟨M, hMK, hM.prop.1, hM.prop.2.1, hM.prop.2.2,
    fun _ hL hLne hLT hLM => hM.eq_of_subset ⟨hL, hLne, hLT⟩ hLM⟩

/-- In a minimal forward-invariant set the homeomorphism restricts to a
homeomorphism onto that same set. All positive orbits are dense there. -/
theorem orbit_subsystem [CompactSpace X] (T : X ≃ₜ X) (x : X) :
    ∃ M : Set X, M ⊆ closure (range fun n : ℕ => T^[n + 1] x) ∧
      IsClosed M ∧ M.Nonempty ∧ ∃ R : M ≃ₜ M,
        Semiconj (Subtype.val : M → X) R T ∧ ForwardMinimal R := by
  obtain ⟨M, hMK, hc, hne, hm, hmin⟩ := minimal_closed_subset T _
    isClosed_closure (range_nonempty _).closure (positive_orbit_invariant T x)
  have him : T '' M = M := by
    refine hmin _ (T.isClosedMap _ hc) (hne.image T) ?_ hm.image_subset
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, hm hy, rfl⟩
  have hinv : M = T ⁻¹' M := by
    ext y
    refine ⟨fun hy => hm hy, fun hy => ?_⟩
    have hTy : T y ∈ T '' M := him.symm ▸ (show T y ∈ M from hy)
    obtain ⟨z, hz, he⟩ := hTy
    exact T.injective he ▸ hz
  let R : M ≃ₜ M := T.sets hinv
  have hsemi : Semiconj (Subtype.val : M → X) R T := fun _ => rfl
  refine ⟨M, hMK, hc, hne, R, hsemi, ?_⟩
  intro y V hV hVne
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hV
  obtain ⟨z, hz⟩ := hVne
  have horb : closure (range fun n : ℕ => T^[n+1] y.val) = M := by
    refine hmin _ isClosed_closure (range_nonempty _).closure
      (positive_orbit_invariant T y.val) (closure_minimal ?_ hc)
    rintro _ ⟨n, rfl⟩
    exact hm.iterate (n + 1) y.prop
  have hz' : z.val ∈ closure (range fun n : ℕ => T^[n+1] y.val) := horb.symm ▸ z.prop
  obtain ⟨_, hw, n, rfl⟩ := mem_closure_iff.mp hz' W hW hz
  refine ⟨n + 1, Nat.succ_pos n, ?_⟩
  change ((R^[n+1] y).val) ∈ W
  rw [hsemi.iterate_right (n + 1) y]
  exact hw

/-- Multiple recurrence in the minimal subsystem is witnessed by an actual
segment of the original orbit because finitely many open tests are open. -/
theorem orbit_cover {X : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X]
    {S : Set ℕ} {r : ℕ} (h : ClopenRecurrence S r) (T : X ≃ₜ X) (x : X)
    (U : Fin r → Set X) (hc : ∀ i, IsClopen (U i)) (hcov : ∀ y, ∃ i, y ∈ U i)
    (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∃ i a d, 0 < a ∧ 0 < d ∧ d ∈ S ∧ ∀ j : ℕ, j ≤ ℓ → T^[a + j * d] x ∈ U i := by
  obtain ⟨M, hMK, hcM, hne, R, hsemi, hmin⟩ := orbit_subsystem T x
  let : CompactSpace M := isCompact_iff_compactSpace.mp hcM.isCompact
  let : Nonempty M := hne.coe_sort
  obtain ⟨i, d, hdS, hd, y, hy⟩ := h M R hmin
    (fun i => Subtype.val ⁻¹' U i) (fun i => (hc i).preimage continuous_subtype_val)
    (fun y => hcov y.val) ℓ hℓ
  let W := ⋂ j ∈ Finset.range (ℓ + 1), ((T : X → X)^[j*d]) ⁻¹' U i
  have hW : IsOpen W :=
    isOpen_biInter_finset fun j _ => (hc i).isOpen.preimage (T.continuous.iterate _)
  have hyW : y.val ∈ W := by
    refine mem_iInter₂.mpr fun j hj => ?_
    change T^[j * d] y.val ∈ U i
    rw [← hsemi.iterate_right (j * d) y]
    exact hy j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  obtain ⟨_, hw, n, rfl⟩ := mem_closure_iff.mp (hMK y.prop) W hW hyW
  refine ⟨i, n + 1, d, Nat.succ_pos _, hd, hdS, ?_⟩
  intro j hj
  rw [Nat.add_comm, iterate_add_apply]
  exact mem_iInter₂.mp hw j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- The two-sided shift. The negative coordinates allow invertibility. -/
def shift (r : ℕ) : (ℤ → Fin r) ≃ₜ (ℤ → Fin r) where
  toFun u z := u (z + 1)
  invFun u z := u (z - 1)
  left_inv u := by ext z; simp
  right_inv u := by ext z; simp
  continuous_toFun := continuous_pi fun z => continuous_apply (z + 1)
  continuous_invFun := continuous_pi fun z => continuous_apply (z - 1)

theorem shift_iterate {r : ℕ} (u : ℤ → Fin r) (n : ℕ) (z : ℤ) :
    (shift r)^[n] u z = u (z + n) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    change (shift r)^[n] u (z + 1) = _
    rw [ih]
    congr 1
    omega

end ClopenCorrespondence

/-- An arithmetic progression along a single orbit suffices for this implication. -/
theorem RLarge.clopenRecurrence {S : Set ℕ} {r : ℕ} (h : RLarge S r) :
    ClopenRecurrence S r := by
  intro X _ _ _ _ T _ U _ hcov ℓ hℓ
  let x : X := Classical.ofNonempty
  choose c hc using (fun n : ℕ => hcov (T^[n] x))
  obtain ⟨a, d, _, hd, hdS, hmono⟩ := h (ℓ + 1) (by omega) c
  refine ⟨c a, d, hdS, hd, T^[a] x, ?_⟩
  intro j hj
  rw [← iterate_add_apply, Nat.add_comm, ← hmono j (by omega)]
  exact hc _

/-- Use the shift orbit of the given coloring, reading only positive indices. -/
theorem ClopenRecurrence.rLarge {S : Set ℕ} {r : ℕ} (h : ClopenRecurrence S r) :
    RLarge S r := by
  intro k hk c
  let u : ℤ → Fin r := fun z => c z.toNat
  let U : Fin r → Set (ℤ → Fin r) := fun i => (fun v => v 0) ⁻¹' {i}
  have hc : ∀ i, IsClopen (U i) :=
    fun i => (isClopen_discrete ({i} : Set (Fin r))).preimage (continuous_apply (0 : ℤ))
  obtain ⟨i, a, d, ha, hd, hdS, hAP⟩ :=
    ClopenCorrespondence.orbit_cover h (ClopenCorrespondence.shift r) u U hc
      (fun v => ⟨v 0, rfl⟩) (k - 1) (by omega)
  have hall : ∀ j : ℕ, j < k → c (a + j * d) = i := by
    intro j hj
    have he := hAP j (by omega)
    change (ClopenCorrespondence.shift r)^[a + j * d] u 0 = i at he
    rw [ClopenCorrespondence.shift_iterate] at he
    simpa only [u, zero_add, Int.toNat_natCast] using he
  refine ⟨a, d, ha, hd, hdS, ?_⟩
  intro j hj
  have ha0 : c a = i := by simpa using hall 0 (by omega)
  exact (hall j hj).trans ha0.symm

/-- Proposition 4.4. The proof also covers zero or one color. -/
theorem rLarge_iff_clopenRecurrence (S : Set ℕ) (r : ℕ) :
    RLarge S r ↔ ClopenRecurrence S r :=
  ⟨RLarge.clopenRecurrence, ClopenRecurrence.rLarge⟩

/-- The binary instance used in the proof of Theorem 1.7(ii). -/
theorem twoLarge_iff_clopenRecurrence (S : Set ℕ) :
    TwoLarge S ↔ ClopenRecurrence S 2 :=
  rLarge_iff_clopenRecurrence S 2

end NilBohr
