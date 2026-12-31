module

public import PMix.VisitMask

/-! # The sparse forced-word estimate, uniform over a class of starting data -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Tree Finset Filter
open scoped Classical
namespace PMix.Window

variable {k : ℕ} {ι : Type*}

def failure (A : ι → Square k) (c η : ℝ) (h : Row k) (S : Set ℝ)
    (n : ℕ) (w : List ι) : Prop :=
  ∃ t ∈ S, ((visits A η h t w n).card:ℝ) ≤ c*n

def flagOf (B : Prop) : ℝ := if B then 1 else 0

theorem imposed_mono (f : ℕ → Prop) (b : ℕ) {n m : ℕ} (h : n ≤ m) :
    imposed f b n ⊆ imposed f b m :=
  filter_subset_filter _ (range_mono h)

theorem block_count {m n : ℕ} (hm : 0 < m) (hn : m ≤ n) :
    0 < n/m ∧ n ≤ 2 * m * (n/m) := by
  have hp := Nat.div_pos hn hm
  have ht := Nat.mul_le_mul_left m hp
  have hd := Nat.mod_add_div n m
  have hh := Nat.mod_lt n hm
  rw [mul_assoc]
  exact ⟨hp,by omega⟩

namespace Frame
variable [Fintype ι] {P : Dictionary ι} {A : ι → Square k} {δ : ℝ} (Q : Frame P A δ)

theorem rare :
    ∃ c γ : ℝ, 0 < c ∧ c < 1/2 ∧ 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {h S r}, Q.Seed h S r → (r:ℝ) ≤ c*n → ∀ (f : ℕ → Prop) (b : ℕ),
      ((imposed f b n).card:ℝ) ≤ c*n →
      (P.trials f).ev b n (fun w ↦ flagOf (failure A c Q.η h S n w)) ≤
        Real.exp (-γ*n) := by
  obtain ⟨d,hd,hd',hp⟩ := Q.sparse_patterns
  have hm : 1 ≤ (Q.m:ℝ) := by exact_mod_cast Q.block
  have hm' : 0 < (Q.m:ℝ) := zero_lt_one.trans_le hm
  let c := d / (4*Q.m)
  let γ := Q.q / (4*Q.m)
  have hc : 0 < c := by unfold c; positivity
  have hq := Q.decay
  have hc' : c < 1/2 := by
    apply (div_lt_iff₀ (by positivity : (0:ℝ) < 4*Q.m)).mpr
    linarith
  refine ⟨c,γ,hc,hc',by unfold γ; positivity,?_⟩
  have ht : ∀ᶠ n : ℕ in atTop, 2/c ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop Q.m,ht] with n hn hcn
  intro h S r hs hr f b hf
  obtain ⟨hN,hn'⟩ := block_count Q.block hn
  let N := n/Q.m
  have hl : Q.m*N ≤ n := Nat.mul_div_le _ _
  have hmN : (n:ℝ) ≤ 2 * Q.m * (N:ℝ) := by exact_mod_cast hn'
  have he : 2 * (c*n) ≤ d*N := by
    unfold c
    field_simp
    linarith only [hmN]
  have hF : ((chargedBlocks f b Q.m N).card:ℝ) ≤ d*N := by
    have hle := (chargedBlocks_card f b Q.m N).trans
      (Nat.add_le_add_right (card_le_card (imposed_mono f b hl)) _)
    apply le_trans (Nat.cast_le.mpr hle)
    push_cast
    linarith only [hf,he,(div_le_iff₀ hc).mp hcn]
  have hg : -(Q.q/2)*N ≤ -γ*n := by
    unfold γ
    field_simp
    linarith only [hmN]
  have hbound := (hp hs f b _ hN hF).trans (Real.exp_le_exp.mpr hg)
  rw [← (P.trials f).tail (Q.sumScores hs N d) hl] at hbound
  refine le_trans ?_ hbound
  apply Trials.mono
  intro w _
  rw [flagOf]
  split
  · rename_i hx
    obtain ⟨t,ht',hv⟩ := hx
    exact Q.covered hs hl w ht' (by linarith only [hr,hv,he])
  · exact sum_nonneg fun _ _ ↦ Q.score_nn _ _ _ _

end Frame
end PMix.Window
