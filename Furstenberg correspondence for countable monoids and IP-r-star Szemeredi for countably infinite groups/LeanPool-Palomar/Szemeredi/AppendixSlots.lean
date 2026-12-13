module

public import Szemeredi.AppendixFinite

/-! # Finite uniform encodings of arbitrary finite distributions -/
@[expose] public section
noncomputable section
open Set Filter
open scoped BigOperators Topology
namespace Szemeredi.Simplex

variable {V C : Type*} [Fintype V] [Fintype C]

def frequency (f : V → C) (x : C) := 𝔼 v, flag (f v = x)

theorem flag_sum (x : C) (f : C → ℝ) : ∑ y, flag (x = y) * f y = f x := by
  classical
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · rw [flag_true rfl,one_mul]
  exact fun y _ h => by rw [flag_false h.symm,zero_mul]

theorem frequency_total [Nonempty V] (f : V → C) : ∑ x, frequency f x = 1 := by
  unfold frequency
  rw [← Finset.expect_sum_comm]
  have h (v : V) : ∑ x, flag (f v = x) = 1 := by
    simpa only [mul_one] using flag_sum (f v) (fun _ => 1)
  simp only [h,Fintype.expect_const]

omit [Fintype C] in
theorem frequency_count (f : V → C) (x : C) [DecidableEq C] :
    frequency f x = Fintype.card {v | f v = x} / (Fintype.card V : ℝ) := by
  classical
  rw [frequency,Fintype.expect_eq_sum_div_card,Fintype.card_subtype,← Finset.sum_boole]
  congr 1
  exact Finset.sum_congr rfl fun v _ => by by_cases h : f v = x <;> simp [flag,h]

variable [Nonempty C]

theorem slots (p : C → ℝ) (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1) (n : ℕ) :
    ∃ f : Fin (n+1) → C, ∀ x, p x ≤ frequency f x + 1/((n : ℝ)+1) := by
  classical
  let b := (n : ℝ)+1
  let r (x : C) := ⌊p x*b⌋₊
  have hb : 0 < b := by unfold b; positivity
  have hs : Fintype.card (Σ x, Fin (r x)) ≤ Fintype.card (Fin (n+1)) := by
    simp only [Fintype.card_sigma,Fintype.card_fin]
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_sum,Nat.cast_add,Nat.cast_one]
    refine le_trans (Finset.sum_le_sum fun x _ => Nat.floor_le (mul_nonneg (hp x) hb.le)) ?_
    rw [← Finset.sum_mul,ht,one_mul]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hs
  let f := Function.extend e Sigma.fst (fun _ => Classical.arbitrary C)
  refine ⟨f,fun x => ?_⟩
  let g : Fin (r x) → {v | f v = x} := fun i =>
    ⟨e ⟨x,i⟩,e.injective.extend_apply _ _ _⟩
  have hg : Function.Injective g := by
    intro i j h
    exact eq_of_heq (Sigma.mk.inj (e.injective (congrArg Subtype.val h))).2
  have hge : (r x : ℝ) ≤ Fintype.card {v | f v = x} := by
    have hh := Fintype.card_le_of_injective g hg
    rw [Fintype.card_fin] at hh
    exact_mod_cast hh
  rw [frequency_count,Fintype.card_fin,Nat.cast_add,Nat.cast_one,← add_div,le_div_iff₀ hb]
  exact (Nat.lt_floor_add_one (p x*b)).le.trans (add_le_add_left hge _)

theorem slot_limit (p : C → ℝ) (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1) :
    ∃ f : ∀ n : ℕ, Fin (n+1) → C, ∀ x, Tendsto (fun n => frequency (f n) x) atTop (𝓝 (p x)) := by
  choose f hf using slots p hp ht
  refine ⟨f,fun x => ?_⟩
  have hzero : Tendsto (fun n : ℕ => 1 / ((n : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h := (tendsto_const_nhds (x := p x)).sub hzero
  have h' := ((tendsto_const_nhds (x := p x)).add (hzero.const_mul
    (Fintype.card C : ℝ))).sub hzero
  simp only [sub_zero,mul_zero,add_zero] at h h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h h' (fun n => ?_) (fun n => ?_)
  · linarith [hf n x]
  · have hh := Finset.single_le_sum (f := fun y => frequency (f n) y +
        1/((n : ℝ)+1) - p y) (fun y _ => sub_nonneg.mpr (hf n y)) (Finset.mem_univ x)
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,ht,frequency_total,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul] at hh
    linarith

end Szemeredi.Simplex
