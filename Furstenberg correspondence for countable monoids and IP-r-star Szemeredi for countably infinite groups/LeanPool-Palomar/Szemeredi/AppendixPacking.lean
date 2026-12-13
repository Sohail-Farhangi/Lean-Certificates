module

public import Szemeredi.AppendixFinite

/-! # Maximal edge-disjoint packing of simplices -/
@[expose] public section
noncomputable section
open Set
open scoped BigOperators
namespace Szemeredi.Simplex

variable {k : ℕ} (H : Graph k)

abbrev Tuple (H : Graph k) := Fin (k+1) → Fin H.n

def Packing (P : Finset (Tuple H)) : Prop :=
  P ⊆ simplices H ∧ ∀ x ∈ P, ∀ y ∈ P, ∀ i, face H x i = face H y i → x = y

theorem packing_exists :
    ∃ P, Packing H P ∧ (sInf (costs H)) ≤ P.card * (k+1) := by
  classical
  let L := Finset.univ.filter (Packing H)
  have hn : L.Nonempty := ⟨∅,by simp [L,Packing]⟩
  obtain ⟨P,hP,hmax⟩ := Finset.exists_max_image L Finset.card hn
  have hp := (Finset.mem_filter.mp hP).2
  let D := (P ×ˢ (Finset.univ : Finset (Fin (k+1)))).image fun z => face H z.1 z.2
  have hc : covers H D := by
    intro x hx
    by_contra! h
    have he (y) (hy : y ∈ P) (i) : face H x i ≠ face H y i :=
      fun hz => h i (Finset.mem_image.mpr
        ⟨(y,i),Finset.mem_product.mpr ⟨hy,Finset.mem_univ _⟩,hz.symm⟩)
    have hn' : x ∉ P := fun hx' => he x hx' 0 rfl
    have hh : Packing H (insert x P) := by
      refine ⟨Finset.insert_subset hx hp.1,?_⟩
      intro y hy z hz i hi
      rcases Finset.mem_insert.mp hy with hy'|hy'
      · subst y
        rcases Finset.mem_insert.mp hz with hz'|hz'
        · exact hz'.symm
        exact (he _ hz' i hi).elim
      rcases Finset.mem_insert.mp hz with hz'|hz'
      · subst z
        exact (he _ hy' i hi.symm).elim
      exact hp.2 _ hy' _ hz' i hi
    have hle := hmax (insert x P) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    rw [Finset.card_insert_of_notMem hn'] at hle
    omega
  refine ⟨P,hp,le_trans (Nat.sInf_le (show D.card ∈ costs H from ⟨D,hc,rfl⟩)) ?_⟩
  exact Finset.card_image_le.trans (by simp)

def packed (P : Finset (Tuple H)) (x : Tuple H) := (H.n : ℝ) * flag (x ∈ P)

theorem packed_nonneg (P : Finset (Tuple H)) (x) : 0 ≤ packed H P x :=
  mul_nonneg (Nat.cast_nonneg _) (flag_nonneg _)

theorem packed_support {P : Finset (Tuple H)} (hp : Packing H P) (x : Tuple H)
    (hx : x ∉ simplices H) : packed H P x = 0 := by
  rw [packed,flag_false (mt (@hp.1 x) hx),mul_zero]

theorem packed_fiber {P : Finset (Tuple H)} (hp : Packing H P)
    (i : Fin (k+1)) (x : Tuple H) :
    (𝔼 v, packed H P (Function.update x i v)) ≤ 1 := by
  classical
  have hn := H.hn
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,div_le_iff₀ (by positivity),one_mul]
  by_cases h : ∃ v, Function.update x i v ∈ P
  · obtain ⟨v,hv⟩ := h
    rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
    · rw [packed,flag_true hv,mul_one]
    intro u _ hu
    have hne : Function.update x i u ∉ P := by
      intro hm
      have he : face H (Function.update x i u) i = face H (Function.update x i v) i := by
        refine Prod.ext rfl (funext fun j => ?_)
        simp [face,i.succAbove_ne j]
      have hj := congrFun (hp.2 _ hm _ hv i he) i
      exact hu (by simpa using hj)
    rw [packed,flag_false hne,mul_zero]
  rw [Finset.sum_eq_zero fun v _ => by rw [packed,flag_false (not_exists.mp h v),mul_zero]]
  exact Nat.cast_nonneg _

theorem packed_average {P : Finset (Tuple H)} (hc : sInf (costs H) ≤ P.card * (k+1)) :
    d H / ((k:ℝ)+1) ≤ 𝔼 x, packed H P x := by
  classical
  have hn := H.hn
  have ht : ∑ x, flag (x ∈ P) = (P.card : ℝ) := by
    calc
      _ = ∑ x, if x ∈ P then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun x _ => by by_cases h : x ∈ P <;> simp [flag,h]
      _ = _ := by rw [Finset.sum_boole]; simp
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_pow,pow_succ]
  unfold packed d
  rw [← Finset.mul_sum,ht,mul_comm (H.n : ℝ),mul_div_mul_right _ _ (by positivity),
    div_right_comm,div_le_div_iff_of_pos_right (by positivity),div_le_iff₀ (by positivity)]
  exact_mod_cast hc

end Szemeredi.Simplex
