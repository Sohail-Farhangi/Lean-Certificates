module

public import Sharp.Questions
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Blocking arbitrary positive generators into a strictly increasing list -/

@[expose] public section

noncomputable section
open Finset

namespace Sharp

namespace Paper
variable {r n : ℕ}

theorem mem_FS {x : Fin r → ℕ} {u : ℕ} :
    u ∈ FS x ↔ ∃ F : Finset (Fin r), F.Nonempty ∧ (∑ i ∈ F, x i) = u := by
  simp [FS]

/-- Forming sums on disjoint nonempty index sets does not introduce any new finite sums. -/
theorem FS_blocks (x : Fin n → ℕ) (J : Fin r → Finset (Fin n))
    (hne : ∀ i, (J i).Nonempty) (hd : ∀ i j, i ≠ j → Disjoint (J i) (J j)) :
    FS (fun i => ∑ j ∈ J i, x j) ⊆ FS x := by
  intro u hu
  obtain ⟨F,hF,rfl⟩ := mem_FS.mp hu
  refine mem_FS.mpr ⟨F.biUnion J,?_,sum_biUnion (fun i _ j _ hij => hd i j hij)⟩
  obtain ⟨i,hi⟩ := hF
  obtain ⟨j,hj⟩ := hne i
  exact ⟨j,mem_biUnion.mpr ⟨i,hi,hj⟩⟩

theorem FS_sorted (x : Fin n → ℕ) : FS (x ∘ Tuple.sort x) ⊆ FS x := by
  intro u hu
  obtain ⟨F,hF,rfl⟩ := mem_FS.mp hu
  exact mem_FS.mpr ⟨F.image (Tuple.sort x),hF.image _,
    sum_image (Tuple.sort x).injective.injOn⟩

theorem IP₀.block {B : Set ℕ} (h : IP₀ B) (N r : ℕ) :
    ∃ y : Fin r → ℕ, (∀ i, N < y i) ∧ StrictMono y ∧ ∀ u ∈ FS y, u ∈ B := by
  let T := N + r + 2
  obtain ⟨v,hv,hB⟩ := h (r*T)
  let x := v ∘ Tuple.sort v
  have hx : Monotone x := Tuple.monotone_sort v
  have xp (i) : 0 < x i := hv _
  let f (i : Fin r) (j : Fin T) := finProdFinEquiv (i,j)
  have hf (i) : Function.Injective (f i) :=
    fun _ _ e => (Prod.mk.inj (finProdFinEquiv.injective e)).2
  let cutoff (i : Fin r) : Fin T := ⟨N+1+i.val,by unfold T; omega⟩
  let J (i) := (Finset.Iio (cutoff i)).image (f i)
  let y (i) := ∑ j ∈ J i, x j
  have lower (i) : N < y i := by
    have ha : #(J i) = N + 1 + i.val := by
      unfold J
      rw [card_image_of_injective _ (hf i),Fin.card_Iio]
    have hb : #(J i) ≤ y i := by
      simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] using
        (sum_le_sum (s := J i) (f := fun _ => 1) (g := x) fun j _ => xp j)
    omega
  refine ⟨y, lower, ?_, ?_⟩
  · intro i j hij
    have hcut : cutoff i < cutoff j := by
      change N+1+i.val < N+1+j.val
      exact Nat.add_lt_add_left hij _
    have hsub : insert (cutoff i) (Iio (cutoff i)) ⊆ Iio (cutoff j) :=
      insert_subset (mem_Iio.mpr hcut) (fun _ hk => mem_Iio.mpr ((mem_Iio.mp hk).trans hcut))
    have ha : ∀ k, x (f i k) ≤ x (f j k) := fun k => hx (show
        k.val + T*i.val ≤ k.val + T*j.val from
          Nat.add_le_add_left (Nat.mul_le_mul_left T hij.le) k.val)
    unfold y J
    rw [sum_image (hf i).injOn,sum_image (hf j).injOn]
    refine (sum_le_sum (s := Iio (cutoff i)) (fun k _ => ha k)).trans_lt ?_
    apply lt_of_lt_of_le _ (sum_le_sum_of_subset (f := fun k => x (f j k)) hsub)
    rw [sum_insert (by simp)]
    exact Nat.lt_add_of_pos_left (xp _)
  · have hne (i) : (J i).Nonempty := by
      by_contra! he
      have h' := lower i
      simp [y,he] at h'
    have hdis (i j) (hij : i ≠ j) : Disjoint (J i) (J j) := by
      apply Finset.disjoint_left.mpr
      intro k hi hj
      obtain ⟨a,_,ea⟩ := mem_image.mp hi
      obtain ⟨b,_,eb⟩ := mem_image.mp hj
      exact hij (Prod.mk.inj (finProdFinEquiv.injective (ea.trans eb.symm))).1
    exact fun u hu => hB u (FS_sorted v (FS_blocks x J hne hdis hu))

theorem IP₀.tail {B : Set ℕ} (h : IP₀ B) (N : ℕ) :
    increasingIP₀ {u | u ∈ B ∧ N < u} := by
  intro r
  obtain ⟨y,hy,hm,hB⟩ := h.block N r
  refine ⟨y,fun i => (Nat.zero_le _).trans_lt (hy i),hm,fun u hu => ⟨hB u hu,?_⟩⟩
  obtain ⟨F,⟨i,hi⟩,rfl⟩ := mem_FS.mp hu
  exact (hy i).trans_le (single_le_sum (fun _ _ => Nat.zero_le _) hi)

theorem ip₀_iff_strict {B : Set ℕ} : IP₀ B ↔ increasingIP₀ B := by
  constructor
  · intro h r
    exact h.block 0 r
  · intro h r
    obtain ⟨x,hx,_,hb⟩ := h r
    exact ⟨x,hx,hb⟩

/-- Dualizing the ranks: meeting all IP₀ sets is equivalent to hitting
every finite-sums set of some fixed length. -/
theorem ip₀_dual (R : Set ℕ) :
    (∀ B : Set ℕ, IP₀ B → ∃ u ∈ B, u ∈ R) ↔
      ∃ r : ℕ, ∀ x : Fin r → ℕ, (∀ i, 0 < x i) → ∃ u ∈ FS x, u ∈ R := by
  constructor
  · intro h
    by_contra! he
    have hc : IP₀ Rᶜ := fun r => by
      obtain ⟨x,hx,hc⟩ := he r
      exact ⟨x,hx,hc⟩
    obtain ⟨u,hu,hR⟩ := h _ hc
    exact hu hR
  · rintro ⟨r,hr⟩ B hB
    obtain ⟨x,hx,hh⟩ := hB r
    obtain ⟨u,hu,hR⟩ := hr x hx
    exact ⟨u,hh u hu,hR⟩

end Paper

end Sharp
