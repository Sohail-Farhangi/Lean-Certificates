module
public import Witness.MeasureLimit
/-! The three possible displacements, with no independence assumed
between a word and the choice of columns. -/
@[expose] public section
noncomputable section
namespace Witness.Tower.Plan
open MeasureTheory Filter Set
open scoped Topology
variable {X : Type*} [MeasurableSpace X] {C : Clock X} (B : Plan C) (T : ℕ → Tile)

def cells (z : ZZ) (p : ℕ × ℕ) :=
  (Finset.range (C.radix p.1)).filter fun i => (B.E p.1).error i p.2 = z

def part (z : ZZ) (p : ℕ × ℕ) := C.col p.1 (B.cells z p)

def Frequency (z : ZZ) (a : ℝ) : Prop :=
  Tendsto (fun p => C.weight p.1 (B.cells z p)) (blocks T) (𝓝 a)

structure Balanced : Prop where
  stay : B.Frequency T 1 (5/8)
  up : B.Frequency T step (3/16)
  down : B.Frequency T step⁻¹ (3/16)

theorem part_iff {z : ZZ} {p : ℕ × ℕ} {x : Point X} :
    x ∈ B.part z p ↔ (B.E p.1).error (C.digit p.1 x.1) p.2 = z := by
  change C.digit p.1 x.1 ∈ B.cells z p ↔ _
  simp [cells,C.digit_lt]

theorem part_meas (z : ZZ) (p : ℕ × ℕ) : MeasurableSet (B.part z p) :=
  C.col_meas _ _

theorem apart {a b : ZZ} (hab : a ≠ b) (p : ℕ × ℕ) :
    Disjoint (B.part a p) (B.part b p) :=
  disjoint_left.mpr fun _ h h' => hab ((B.part_iff.mp h).symm.trans (B.part_iff.mp h'))

theorem one_of_three (p : ℕ × ℕ) (x : Point X) :
    x ∈ B.part 1 p ∨ x ∈ B.part step p ∨ x ∈ B.part step⁻¹ p := by
  simp only [B.part_iff]
  have h := (B.E p.1).error_small (C.digit p.1 x.1) p.2
  let e := (B.E p.1).error (C.digit p.1 x.1) p.2
  change -1 ≤ e.toAdd ∧ e.toAdd ≤ 1 at h
  rcases (show e.toAdd = 0 ∨ e.toAdd = 1 ∨ e.toAdd = -1 by omega) with h'|h'|h'
  · exact Or.inl (Multiplicative.toAdd.injective h')
  · exact Or.inr (Or.inl (Multiplicative.toAdd.injective h'))
  · exact Or.inr (Or.inr (Multiplicative.toAdd.injective h'))

def combine (D : ZZ → Set (Point X)) (p : ℕ × ℕ) :=
  (B.part 1 p ∩ D 1) ∪ ((B.part step p ∩ D step) ∪ (B.part step⁻¹ p ∩ D step⁻¹))

theorem combine_meas {D : ZZ → Set (Point X)} (hd : ∀ z, MeasurableSet (D z)) (p) :
    MeasurableSet (B.combine D p) :=
  ((B.part_meas 1 p).inter (hd _)).union (((B.part_meas step p).inter (hd _)).union
    ((B.part_meas step⁻¹ p).inter (hd _)))

theorem in_combine {D : ZZ → Set (Point X)} {p : ℕ × ℕ} {x : Point X} :
    x ∈ B.combine D p ↔ x ∈ D ((B.E p.1).error (C.digit p.1 x.1) p.2) := by
  constructor
  · rintro (⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩) <;> rwa [B.part_iff.mp ha]
  · intro hx
    rcases B.one_of_three p x with h|h|h <;> rw [B.part_iff.mp h] at hx
    · exact Or.inl ⟨h,hx⟩
    · exact Or.inr (Or.inl ⟨h,hx⟩)
    · exact Or.inr (Or.inr ⟨h,hx⟩)

end Witness.Tower.Plan
