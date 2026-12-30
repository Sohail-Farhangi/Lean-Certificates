module

public import Sharp.Block
public import Mathlib.Data.Nat.Pairing

/-! # A universal countable list of labelled blocks for Section 5 -/

@[expose] public section

noncomputable section
open Finset Real Filter Topology

namespace Sharp

theorem positive_fraction {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ A B : ℕ, 0 < B ∧ a < A / (B:ℝ) ∧ (A:ℝ)/B < b := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hab
  rw [Rat.cast_def] at hq hq'
  have hd : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  have hnum : (0:ℝ) < q.num := (mul_pos ha hd).trans ((lt_div_iff₀ hd).mp hq)
  have hn : 0 < q.num := by exact_mod_cast hnum
  refine ⟨q.num.toNat,q.den,q.den_pos,?_⟩
  rw [show (q.num.toNat:ℝ) = q.num by exact_mod_cast Int.toNat_of_nonneg hn.le]
  exact ⟨hq,hq'⟩

def smallErr (j : ℕ) := 1/((j:ℝ)+1)

theorem smallErr_pos (j : ℕ) : 0 < smallErr j := by unfold smallErr; positivity

theorem smallErr_limit : Tendsto smallErr atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def tag (j : ℕ) : ℝ :=
  let q := ((j.unpair.1.unpair.1 : ℕ):ℝ) / j.unpair.1.unpair.2
  if 2 < q then q else 3

theorem tag_big (j : ℕ) : 2 < tag j := by
  unfold tag
  dsimp only
  split <;> first | assumption | norm_num

theorem tag_dense {s : ℝ} (hs : 2 < s) (j : ℕ) :
    ∃ i, j ≤ i ∧ s < tag i ∧ tag i < s + smallErr j := by
  obtain ⟨A,B,_,ha,hb⟩ := positive_fraction (by linarith : 0 < s)
    (lt_add_of_pos_right _ (smallErr_pos j))
  refine ⟨Nat.pair (Nat.pair A B) j, Nat.right_le_pair .., ?_⟩
  simp only [tag, Nat.unpair_pair, ite_eq_left (hs.trans ha)]
  exact ⟨ha,hb⟩


theorem exists_tag_block (i : ℕ) :
    ∃ b : Block, tag i < b.p ∧ b.p < tag i + smallErr i ∧ b.err = smallErr i ∧ i ≤ b.n := by
  have h := tag_big i
  obtain ⟨A,B,hB,ha,hb⟩ := positive_fraction (by linarith : 0 < tag i)
    (lt_add_of_pos_right _ (smallErr_pos i))
  obtain ⟨b,hp,he,hn⟩ := make_block _ _ (h.trans ha) (smallErr_pos i) ⟨A,B,hB,rfl⟩ i
  exact ⟨b,hp.symm ▸ ha,hp.symm ▸ hb,he,hn⟩

def blockAt (i : ℕ) : Block := (exists_tag_block i).choose

theorem blockAt_spec (i : ℕ) :
    tag i < (blockAt i).p ∧ (blockAt i).p < tag i + smallErr i ∧
    (blockAt i).err = smallErr i ∧ i ≤ (blockAt i).n :=
  (exists_tag_block i).choose_spec

/-- One list works simultaneously for the continuum of exponents. -/
theorem catalogue_limit {s : ℝ} (hs : 2 < s) :
    ∃ i : ℕ → ℕ, Tendsto i atTop atTop ∧ (∀ j, s < tag (i j)) ∧
      Tendsto (fun j => (blockAt (i j)).p) atTop (𝓝 s) ∧
      Tendsto (fun j => (blockAt (i j)).err) atTop (𝓝 0) := by
  choose i hi hl hu using tag_dense hs
  have ht : Tendsto i atTop atTop := tendsto_atTop_mono hi tendsto_id
  have he : Tendsto (fun j => smallErr (i j)) atTop (𝓝 0) := smallErr_limit.comp ht
  refine ⟨i,ht,hl,?_,by simp_rw [fun a => (blockAt_spec a).2.2.1]; exact he⟩
  have ht' : Tendsto (fun j => s + smallErr j + smallErr (i j)) atTop (𝓝 s) := by
    simpa only [add_zero] using ((tendsto_const_nhds (x := s)).add smallErr_limit).add he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun j => ((hl j).trans (blockAt_spec _).1).le) fun j =>
    (blockAt_spec _).2.1.le.trans (add_le_add_left (hu j).le _)

end Sharp
