module
public import Revision.EMove
public import Revision.EBlock

/-! Replace the leftmost event first. Only the unprocessed later block has to be measurable in the finite future. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal


open Lifting MeasurableSpace
variable {Z : Process} {A B C : Set Z.Y}


theorem block_lower {m : ℕ} {δ ε : ℝ} (ha : MeasurableSet A)
    (h : Estimate Z.μ A B δ ε (stages Z A) m) (hd : 0 < δ) (hl : δ ≤ 1)
    (he : 0 < ε) (hc : MeasurableSet[remote Z A] C)
    {I : Finset ℤ} (hi : spaced m I) (hs : C ⊆ block Z B I) :
    (δ^I.card - I.card * ε) * Z.μ.real C ≤ Z.μ.real (C ∩ block Z A I) := by
  induction I using Finset.induction_on_min with
  | empty =>
    rw [show block Z A ∅ = Set.univ by ext; simp [block]]
    simp
  | insert t I ht ih =>
    have hi' : spaced m I := fun i hx j hy =>
      hi i (mem_insert_of_mem hx) j (mem_insert_of_mem hy)
    have hs' : C ⊆ block Z B I := fun _ hx j hj => hs hx j (mem_insert_of_mem hj)
    have hw : MeasurableSet[future Z A (t+m)] (C ∩ block Z A I) :=
      ((remote_le Z A _ _ hc)).inter (block_meas fun j hj =>
        tr_basic Z A (hi t (mem_insert_self _ _) j (mem_insert_of_mem hj) (ht j hj)))
    have hh := estimate_at ha h t hc (fun _ hx => hs hx t (mem_insert_self _ _))
      hw Set.inter_subset_left
    have hx : C ∩ block Z A (insert t I) = C ∩ block Z A I ∩ tr Z t A := by
      ext x
      simp only [Set.mem_inter_iff,tr,Set.mem_preimage,block,Set.mem_ofPred_eq,Finset.forall_mem_insert]
      tauto
    have hn : t ∉ I := fun h => (lt_irrefl _) (ht t h)
    rw [hx,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,pow_succ]
    have h₀ : 0 ≤ (I.card:ℝ) * ε * Z.μ.real C :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) he.le) measureReal_nonneg
    linarith [mul_le_mul_of_nonneg_left (ih hi' hs') hd.le,mul_le_mul_of_nonneg_right hl h₀]

end Katznelson.TailBound
end
