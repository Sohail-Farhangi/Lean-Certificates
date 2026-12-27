module
public import Revision.ELower
public import Revision.EBudget

/-! A single tail event and modulus work uniformly for every spaced pattern of the given size. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal


open Lifting MeasurableSpace
variable {Z : Process} {A B C : Set Z.Y}


theorem thin (ha : Z.Pos A) (n : ℕ) :
    ∃ (m : ℕ) (B : Set Z.Y), 0 < m ∧ MeasurableSet[remote Z A] B ∧ 0 < Z.μ.real B ∧
      ∀ I : Finset ℤ, I.card ≤ n → spaced m I →
        Z.μ.real (block Z B I) ≤ m * Z.μ.real (block Z A I) := by
  have hs : ∀ i, stages Z A i ≤ Z.meas := fun _ => future_le Z A ha.1 _
  have hf : Antitone (stages Z A) := fun _ _ h => later Z A (by exact_mod_cast h)
  have hp : 0 < Z.μ.real A := ENNReal.toReal_pos ha.2.ne' (measure_ne_top _ _)
  obtain ⟨δ,hd,hl,hh⟩ := relative ha.1 hp hs hf
  obtain ⟨ε,he,M,hM⟩ := budget hd hl n
  obtain ⟨m,D,hm,hD,hp',h⟩ := hh ε he M
  obtain ⟨hm',hb⟩ := hM m hm
  refine ⟨m,D,hm',hD,hp',fun I hi hs' => ?_⟩
  have hc : MeasurableSet[remote Z A] (block Z D I) :=
    block_meas fun j _ => remote_shift hD j
  have hr := (block_lower ha.1 h hd hl he hc hs' Set.Subset.rfl).trans
    (measureReal_mono Set.inter_subset_right)
  have hw := mul_le_mul_of_nonneg_right (hb _ hi) (measureReal_nonneg (μ:=Z.μ) (s:=block Z D I))
  rw [one_mul,mul_assoc] at hw
  exact hw.trans (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))

end Katznelson.TailBound
end
