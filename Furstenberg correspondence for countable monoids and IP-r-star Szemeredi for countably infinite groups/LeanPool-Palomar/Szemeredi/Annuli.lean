module

public import Szemeredi.WAP
public import Szemeredi.Density
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

@[expose] public section
noncomputable section
open Set FreeGroup
namespace Szemeredi.Annuli
variable {α : Type*} [DecidableEq α]

/-- Triangular numbers marking the annulus boundaries. -/
def boundary (n : ℕ) := ∑ j ∈ Finset.range n, (j + 1)

theorem boundary_succ (n : ℕ) : boundary (n+1) = boundary n + (n+1) :=
  Finset.sum_range_succ _ _

theorem boundary_twice (n : ℕ) : 2 * boundary n = n*(n+1) := by
  induction n with
  | zero => simp [boundary]
  | succ n ih =>
    rw [boundary_succ,mul_add,ih]
    ring

theorem boundary_eq (n : ℕ) : boundary n = n*(n+1)/2 := by
  rw [← boundary_twice,Nat.mul_div_cancel_left _ (by decide)]

theorem boundary_strict : StrictMono boundary :=
  strictMono_nat_of_lt_succ fun n => by rw [boundary_succ]; omega

theorem boundary_ge (n : ℕ) : n ≤ boundary n := by
  cases n with
  | zero => omega
  | succ n => rw [boundary_succ]; omega

/-- The example specializes to the two-generator free group using α = Fin 2. -/
def retained (α : Type*) [DecidableEq α] : Set (FreeGroup α) :=
  {x | ∃ j, boundary (2*j) ≤ x.norm ∧ x.norm < boundary (2*j+1)}

theorem gap {x : FreeGroup α} {i : ℕ} (hl : boundary (2*i+1) ≤ x.norm)
    (hu : x.norm < boundary (2*i+1+1)) : x ∉ retained α := by
  rintro ⟨j,hj,hj'⟩
  rcases le_or_gt j i with h|h
  · have h₁ := boundary_strict.monotone (show 2*j+1 ≤ 2*i+1 by omega)
    omega
  · have h₁ := boundary_strict.monotone (show 2*i+1+1 ≤ 2*j by omega)
    omega

theorem fit [Nonempty α] (F : Finset (FreeGroup α)) (n : ℕ)
    (hn : 2 * F.sup FreeGroup.norm ≤ n) :
    ∃ t : FreeGroup α, ∀ a ∈ F, boundary n ≤ (a*t).norm ∧ (a*t).norm < boundary (n+1) := by
  obtain ⟨t,ht⟩ := FreeGroup.norm_surjective (α := α) (boundary n + F.sup FreeGroup.norm)
  refine ⟨t,fun a ha => ?_⟩
  have h₁ := FreeGroup.norm_mul_le a t
  have h₂ := FreeGroup.norm_mul_le a⁻¹ (a*t)
  rw [inv_mul_cancel_left,FreeGroup.norm_inv_eq] at h₂
  have h₃ := Finset.le_sup (f := FreeGroup.norm) ha
  rw [boundary_succ]
  omega

theorem retained_thick [Nonempty α] : RightThick (retained α) := by
  intro F
  obtain ⟨t,ht⟩ := fit F (2*F.sup FreeGroup.norm) le_rfl
  exact ⟨t,fun a ha => ⟨F.sup FreeGroup.norm,ht a ha⟩⟩

theorem removed_thick [Nonempty α] : RightThick (retained α)ᶜ := by
  intro F
  obtain ⟨t,ht⟩ := fit F (2*F.sup FreeGroup.norm+1) (by omega)
  exact ⟨t,fun a ha => gap (ht a ha).1 (ht a ha).2⟩

local instance wordCountable [Countable α] : Countable (FreeGroup α) :=
  inferInstanceAs (Countable (Quot _))

theorem full_density [Countable α] [Nonempty α] :
    dmp (retained α) = 1 ∧ dmp (retained α)ᶜ = 1 :=
  ⟨(dmp_one_iff _).mpr retained_thick,(dmp_one_iff _).mpr removed_thick⟩

theorem extreme_contents [Countable α] [Nonempty α]
    [TopologicalSpace (FreeGroup α)] [DiscreteTopology (FreeGroup α)]
    (m : Amenable.Mean (FreeGroup α)) (hm : Amenable.WAPInvariant m) :
    dmp (retained α) = 1 ∧ Amenable.lowerWAP m (retained α) = 0 ∧
      Amenable.upperWAP m (retained α) = 1 := by
  obtain ⟨hB,hD⟩ := full_density (α := α)
  exact ⟨hB,Amenable.lowerWAP_zero m hm _ hD,
    le_antisymm (Amenable.upperWAP_le_one m hm _) (hB.ge.trans (Amenable.wap_bounds m hm _).2)⟩

/-- Cyclic reduction gives a lower bound for the lengths of powers. -/
theorem power_length {a : FreeGroup α} (ha : a ≠ 1) (n : ℕ) :
    n ≤ (a^n).norm := by
  have hne : reduceCyclically a.toWord ≠ [] := by
    intro h
    have h' := congrArg FreeGroup.mk
      (reduceCyclically.conj_conjugator_reduceCyclically a.toWord)
    rw [h, List.append_nil, ← mul_mk, ← inv_mk, mul_inv_cancel, mk_toWord] at h'
    exact ha h'.symm
  have hpos : 0 < (reduceCyclically a.toWord).length := List.length_pos_of_ne_nil hne
  by_cases hn : n = 0
  · omega
  rw [FreeGroup.norm, toWord_pow, reduceCyclically.reduce_flatten_replicate isReduced_toWord,
    ite_eq_right hn,List.length_append,List.length_append,List.length_flatten,
    List.map_replicate,List.sum_replicate,smul_eq_mul]
  have := Nat.le_mul_of_pos_right n hpos
  omega

/-- Every nonconstant ray leaves the retained annuli. -/
theorem escape (w a : FreeGroup α) (ha : a ≠ 1) :
    ∃ n : ℕ, w*a^n ∉ retained α := by
  let j := w.norm + a.norm
  let L := boundary (2*j+1)
  have hw : w.norm < L := by
    have := boundary_ge (2*j+1)
    unfold L
    have hle : w.norm ≤ j := Nat.le_add_right _ _
    omega
  have h : ∃ n : ℕ, L ≤ (w*a^n).norm := by
    let n := L + w.norm
    have h₁ := FreeGroup.norm_mul_le w⁻¹ (w*a^n)
    rw [inv_mul_cancel_left,FreeGroup.norm_inv_eq] at h₁
    have h₂ := power_length ha n
    refine ⟨n,?_⟩
    unfold n at *
    omega
  have hn : Nat.find h ≠ 0 := by
    intro h0
    have := Nat.find_spec h
    rw [h0,pow_zero,mul_one] at this
    omega
  refine ⟨Nat.find h,gap (i := j) (Nat.find_spec h) ?_⟩
  have hmin := Nat.find_min h (m := Nat.find h - 1) (by omega)
  have hmul := FreeGroup.norm_mul_le (w*a^(Nat.find h - 1)) a
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)] at hmul
  rw [boundary_succ (2*j+1)]
  change (w*a^Nat.find h).norm < L + (2*j+1+1)
  have hj : a.norm ≤ j := Nat.le_add_left _ _
  omega

theorem no_coset (w : FreeGroup α) (H : Subgroup (FreeGroup α)) (hH : H ≠ ⊥) :
    ∃ x ∈ H, w*x ∉ retained α := by
  obtain ⟨a,ha⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hH
  obtain ⟨n,hn⟩ := escape w a.val (fun he => ha (Subtype.ext he))
  exact ⟨a.val ^ n,H.pow_mem a.property n,hn⟩

end Szemeredi.Annuli
