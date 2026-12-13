module

public import Szemeredi.Simplex
public import Mathlib.Algebra.Order.BigOperators.Expect

/-! # Fractional packing bounds for finite partite simplices -/
@[expose] public section
noncomputable section
open Set
open scoped BigOperators
namespace Szemeredi.Simplex

variable {k : ℕ}

def flag (P : Prop) : ℝ := by classical exact if P then 1 else 0

theorem flag_true {P : Prop} (h : P) : flag P = 1 := by simp [flag,h]
theorem flag_false {P : Prop} (h : ¬ P) : flag P = 0 := by simp [flag,h]
theorem flag_nonneg (P : Prop) : 0 ≤ flag P := by
  by_cases h : P <;> simp [flag,h]

section Tuples

variable {V : Type*} [Fintype V]

theorem sum_over_fiber (i : Fin (k+1)) (y : Fin k → V)
    (w : (Fin (k+1) → V) → ℝ) :
    ∑ x, flag (i.removeNth x = y) * w x = ∑ v : V, w (i.insertNth (α := fun _ => V) v y) := by
  classical
  rw [← Equiv.sum_comp (i.insertNthEquiv (fun _ => V)),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  simp [Fin.insertNthEquiv_apply,Fin.removeNth_insertNth,flag,ite_mul]

theorem fiber_expect {i : Fin (k+1)} (y : Fin k → V)
    {w : (Fin (k+1) → V) → ℝ} [Nonempty V]
    (hw : ∀ x, 𝔼 v, w (Function.update x i v) ≤ 1) :
    ∑ x, flag (i.removeNth x = y) * w x ≤ (Fintype.card V : ℝ) := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  have ht := hw (i.insertNth (α := fun _ => V) v y)
  simp_rw [← Fin.insertNth_removeNth,Fin.removeNth_insertNth] at ht
  rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by exact_mod_cast Fintype.card_pos),one_mul] at ht
  rwa [sum_over_fiber]

end Tuples

theorem t_eq_expect (H : Graph k) :
    t H = 𝔼 x, flag (x ∈ simplices H) := by
  classical
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  rw [Nat.cast_pow,t]
  congr 1
  calc
    _ = ∑ x, if x ∈ simplices H then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]
      simp
    _ = _ := Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ simplices H <;> simp [flag,hx]

/-- A nonnegative weight supported on simplices, whose mean along each
edge fibre is at most one, is bounded in mean by the deletion cost. -/
theorem cost_bound (H : Graph k) (w : (Fin (k+1) → Fin H.n) → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hs : ∀ x, x ∉ simplices H → w x = 0)
    (hc : ∀ i x, 𝔼 v, w (Function.update x i v) ≤ 1) :
    𝔼 x, w x ≤ d H := by
  classical
  have hn := H.hn
  have : NeZero H.n := ⟨hn.ne'⟩
  obtain ⟨D,hD,hcD⟩ := Nat.sInf_mem (show (costs H).Nonempty from ⟨_,feasible _⟩)
  let wt (e : Edge k H.n) (x : Fin (k+1) → Fin H.n) :=
    flag (e.1.removeNth x = e.2) * w x
  have hb (x : Fin (k+1) → Fin H.n) : w x ≤ ∑ e ∈ D, wt e x := by
    have hnn (e : Edge k H.n) (_ : e ∈ D) : 0 ≤ wt e x :=
      mul_nonneg (flag_nonneg _) (hw x)
    by_cases hx : x ∈ simplices H
    · obtain ⟨i,hi⟩ := hD x hx
      have hm : wt (face H x i) x = w x := by
        change flag (i.removeNth x = i.removeNth x) * w x = w x
        rw [flag_true rfl,one_mul]
      exact hm.ge.trans (Finset.single_le_sum hnn hi)
    · rw [hs x hx]
      exact Finset.sum_nonneg hnn
  have he (e : Edge k H.n) : ∑ x, wt e x ≤ (H.n : ℝ) := by
    simpa only [Fintype.card_fin] using fiber_expect e.2 (hc e.1)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hb x)
  rw [Finset.sum_comm] at h
  have h' := h.trans (Finset.sum_le_sum fun e _ => he e)
  rw [Finset.sum_const,nsmul_eq_mul,hcD] at h'
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_pow,d,pow_succ,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_comm _ (H.n : ℝ),← mul_assoc]
  exact mul_le_mul_of_nonneg_right h' (by positivity)

section Coding

variable {V : Type*} [Fintype V] [Nonempty V]

abbrev encodeGraph (P : Fin (k+1) → (Fin (k+1) → V) → Prop) (v : V) :
    Graph k := by
  classical
  let e := (Fintype.equivFin V).symm
  exact ⟨Fintype.card V,Fintype.card_pos,
    Finset.univ.filter fun a => P a.1 (a.1.insertNth (α := fun _ => V) v (e ∘ a.2))⟩

theorem encode_simplex (P : Fin (k+1) → (Fin (k+1) → V) → Prop)
    (hp : ∀ i x v, P i (Function.update x i v) ↔ P i x)
    (v : V) (x : Fin (k+1) → Fin (Fintype.card V)) :
    x ∈ simplices (encodeGraph P v) ↔ ∀ i, P i ((Fintype.equivFin V).symm ∘ x) := by
  classical
  rw [simplices,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
  apply forall_congr'
  intro i
  simp only [face,encodeGraph,Finset.mem_filter,Finset.mem_univ,true_and]
  change P i (i.insertNth v (i.removeNth ((Fintype.equivFin V).symm ∘ x))) ↔ _
  rw [Fin.insertNth_removeNth,hp]

/-- Uniform vertex classes can have any common finite type. Scope of a row
is expressed as invariance when the omitted vertex alone changes. -/
theorem weighted_line {a b : ℝ} (ha : 0 ≤ a) (hl : ∀ H : Graph k, a*d H+b ≤ t H)
    (P : Fin (k+1) → (Fin (k+1) → V) → Prop)
    (hp : ∀ i x v, P i (Function.update x i v) ↔ P i x)
    (w : (Fin (k+1) → V) → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hs : ∀ x, ¬ (∀ i, P i x) → w x = 0)
    (hc : ∀ i x, 𝔼 v, w (Function.update x i v) ≤ 1) :
    a * (𝔼 x, w x) + b ≤ 𝔼 x, flag (∀ i, P i x) := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  let H := encodeGraph P v
  let e := (Fintype.equivFin V).symm
  let E := Equiv.arrowCongr (Equiv.refl (Fin (k+1))) e
  let W := fun x => w (E x)
  have he (x) : x ∈ simplices H ↔ ∀ i, P i (E x) := encode_simplex P hp v x
  have hd : (𝔼 x, w x) ≤ d H := by
    rw [← Fintype.expect_equiv E W w (fun _ => rfl)]
    apply cost_bound H W (fun _ => hw _) (fun x hx => hs _ (mt (he x).mpr hx))
    intro i x
    apply le_trans _ (hc i (E x))
    refine le_of_eq (Fintype.expect_equiv e _ _ (fun u => congrArg w ?_))
    funext j
    change e (Function.update x i u j) = Function.update (e ∘ x) i (e u) j
    by_cases h : j = i <;> simp [h]
  refine (add_le_add_left (mul_le_mul_of_nonneg_left hd ha) _).trans ((hl H).trans ?_)
  rw [t_eq_expect]
  exact le_of_eq (Fintype.expect_equiv E _ _ (fun x => congrArg flag (propext (he x))))

end Coding

end Szemeredi.Simplex
