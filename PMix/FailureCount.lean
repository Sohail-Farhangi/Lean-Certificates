module

public import PMix.BlockCount
public import PMix.Mismatch

/-! # Counting bad times on a first-return section -/
@[expose] public section
noncomputable section
open PMix.Rauzy MeasureTheory Set
open scoped Classical
namespace PMix.Cuts

def Gap (T : ℝ → ℝ) (B : Set ℝ) (D : ℕ) :=
  ∀ y ∈ B, ∀ k : ℕ, 0 < k → k < D → T^[k] y ∉ B

theorem failure_count {T f : ℝ → ℝ} {B : Set ℝ} {D n N : ℕ} {c : ℝ}
    {s : Finset ℕ} (hg : Gap T B D) (hc : 0 ≤ c) (hD : n ≤ N*D)
    (hs : ∀ i ∈ s, i < n)
    (hw : ∀ i ∈ s, ∃ W : Set ℝ, MeasurableSet W ∧ c ≤ μ.real W ∧
      W ⊆ failAt T f n ∧ ∀ y ∈ W, T^[n-i] y ∈ B) :
    (s.card:ℝ)*c ≤ N * μ.real (failAt T f n) := by
  choose! W hm hl he hb using hw
  refine count_all hc (fun b ↦ count_block he hm hl ?_ b) (fun i hi ↦ (hs i hi).trans_le hD)
  intro i hi j hj hij hd
  refine disjoint_left.mpr fun y hy hy' ↦ ?_
  apply hg _ (hb _ hj y hy') (j-i) (by omega) (by omega)
  rw [← Function.iterate_add_apply,show j-i+(n-j)=n-i by have := hs j hj; omega]
  exact hb _ hi y hy

def Stable (T f : ℝ → ℝ) (B : Set ℝ) (n : ℕ) (c : ℝ) :=
    ∀ y ∈ Ico (0:ℝ) 1, ∃ W : Set ℝ, MeasurableSet W ∧ c ≤ μ.real W ∧
      ∀ l ≤ n, ∀ z ∈ W, f (T^[l] z) = f (T^[l] y) ∧ (T^[l] y ∈ B → T^[l] z ∈ B)

namespace Clock

theorem count {d : ℕ} {p : Rows (Fin d)} {x : Fin d → ℝ} {h : Fin d → ℕ}
    {T f : ℝ → ℝ} {D n N : ℕ} {c : ℝ}
    (hg : Gap T (base x) D) (hc : 0 ≤ c) (hD : n ≤ N*D)
    (hs : ∀ y, Inside p x h T y → y ∈ Ico (0:ℝ) 1)
    (hw : Stable T f (base x) n c) :
    ((bad p x h T f n).card:ℝ)*c ≤ N * μ.real (failAt T f n) := by
  apply failure_count hg hc hD (fun _ hi ↦ Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
  intro i hi
  have he := (Finset.mem_filter.mp hi).2
  unfold Agrees at he
  push Not at he
  obtain ⟨y,hy,hb,hf⟩ := he
  obtain ⟨W,hm,hl,ht⟩ := hw y (hs y hy)
  refine ⟨W,hm,hl,?_,fun z hz ↦ (ht _ (Nat.sub_le n i) z hz).2 hb⟩
  intro z hz
  have h₀ := (ht 0 (Nat.zero_le _) z hz).1
  change f z = f y at h₀
  change f (T^[n] z) ≠ f z
  rwa [(ht n le_rfl z hz).1,h₀]

end Clock
end PMix.Cuts
