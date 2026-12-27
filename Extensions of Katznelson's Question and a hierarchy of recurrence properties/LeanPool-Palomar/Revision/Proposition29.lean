module
public import Revision.EHZero

/-! Proposition 29.2 and the entropy-reduction equivalence for arbitrary bounded-cardinality families. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal


open Lifting MeasurableSpace
variable {Z : Process} {A B C : Set Z.Y}


theorem proposition29_2 (ha : Z.Pos A) (n : ℕ) :
    ∃ (Y : Process) (D : Set Y.Y), ZeroEntropy Y ∧ Y.Pos D ∧
      ∀ I : Finset ℤ, 1 ≤ I.card → I.card ≤ n →
        Y.μ (block Y D I) ≤ Z.μ (block Z A I) := by
  obtain ⟨m,B,hm,hb,hp,hh⟩ := thin ha n
  have : NeZero m := ⟨hm.ne'⟩
  let Y := tailSystem (Z:=Z) ha.1
  refine ⟨clock m Y,slice m Y B,clock_zero m (tail_zero ha.1),
    slice_positive ha.1 hb hp,fun I hi hl => ?_⟩
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (per_pattern ha.1 hb (card_pos.mp hi) (hh I hl))

def DensityRegular (F : Set (Finset ℤ)) (P : Process → Prop) :=
  ∀ Y, P Y → ∀ D, Y.Pos D → ∃ I ∈ F, 0 < Y.μ (block Y D I)

theorem zero_iff {F : Set (Finset ℤ)} {n : ℕ} (hF : ∀ I ∈ F, I.card ≤ n) :
    DensityRegular F ZeroEntropy ↔ DensityRegular F (fun _ => True) := by
  refine ⟨?_,fun h Y _ => h Y trivial⟩
  intro h Y _ D hd
  obtain ⟨W,E,hw,he,hh⟩ := proposition29_2 hd n
  obtain ⟨I,hi,hp⟩ := h W hw E he
  refine ⟨I,hi,?_⟩
  by_cases h0 : I = ∅
  · subst I
    rw [show block Y D ∅ = Set.univ by ext; simp [block],measure_univ]
    exact one_pos
  exact hp.trans_le (hh I (card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)) (hF I hi))

end Katznelson.TailBound
end
