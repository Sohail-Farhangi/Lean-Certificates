module

public import NilBohr.AlweissWeightedCircleTower
public import NilBohr.V4
public import NilBohr.ArithmeticOrbits

/-! # The recurrent set and the separation argument

The set of Alweiss and both coloring obstructions are unconditional.
The binary largeness of the enlarged set uses a pair criterion proved in Paper.lean.
-/

@[expose] public section
namespace NilBohr

/-- The existence theorem used from the earlier work of Alweiss. -/
theorem Alweiss.recurrent_obstruction :
    ∃ E : Set ℕ, NilBohrRecurrent E ∧ ¬ TwoLarge E :=
  Alweiss.seed_of_graph (Alweiss.graph_of_towers Alweiss.weighted_circle_tower)

/-- The phase construction gives a summable sequence and a single
200-term binary obstruction to all the allowed differences. -/
theorem Alweiss.phase_witness :
    ∃ α : ℕ → ℝ, Summable α ∧ NilBohrRecurrent (Alweiss.PhaseSet α) ∧
      ∃ c : ℕ → Fin 2, ∀ d ∈ Alweiss.PhaseSet α, ∀ a : ℕ,
        ¬ ∀ j : ℕ, j < 200 → c (a + j*d) = c a := by
  obtain ⟨α, hs, hr⟩ := Alweiss.fromPrefix (Alweiss.fromPointwise
    (Alweiss.fromGraph (Alweiss.graph_of_towers Alweiss.weighted_circle_tower)))
  exact ⟨α,hs,hr,Alweiss.color α,fun _ hd a => Alweiss.blocks hs hd a⟩

namespace V4
open NilSystems

/-- All parts of the witness construction except binary largeness.
The difference set in the conclusion is syndetic. -/
theorem syndetic_obstruction :
    ∃ E : Set ℕ, NilBohrRecurrent E ∧ ¬ TwoLarge E ∧
      Syndetic (offThree ∪ E) ∧ NilBohrRecurrent (offThree ∪ E) ∧
      ¬ RLarge (offThree ∪ E) 3 ∧ ¬ VanDerWaerdenLarge (offThree ∪ E) ∧
      Disjoint offThree (E \ offThree) ∧ offThree ∪ (E \ offThree) = offThree ∪ E ∧
      ¬ TwoLarge offThree ∧ ¬ TwoLarge (E \ offThree) ∧
      Syndetic (offTwo ∪ E) ∧ NilBohrRecurrent (offTwo ∪ E) ∧ ¬ RLarge (offTwo ∪ E) 3 := by
  obtain ⟨E, hr, he⟩ := Alweiss.recurrent_obstruction
  obtain ⟨hd,hu,ha,hb⟩ := split_offThree E he
  have ht := not_three_large_union he
  exact ⟨E,hr,he,offThree_syndetic.mono Set.subset_union_left, hr.mono Set.subset_union_right,
    ht, fun h => ht (h 3 (by decide)), hd,hu,ha,hb,offTwo_syndetic.mono Set.subset_union_left,
    hr.mono Set.subset_union_right,not_three_large_union_odd he⟩

theorem piecewise_equivalence (cube : CubeSeparation ArithmeticSystem)
    {S : Set ℕ} (hs : PiecewiseSyndetic S) : TwoLarge S ↔ NilBohrRecurrent S :=
  ⟨Theorems.twoLarge_nilBohrRecurrent, piecewise_of_arithmetic_lifting cube.lift hs⟩

/-- Corollary 4.5, disjoint partition, and Remark 4.6 under one hypothesis. -/
theorem separation (cube : CubeSeparation ArithmeticSystem) :
    ∃ E : Set ℕ, NilBohrRecurrent E ∧ ¬ TwoLarge E ∧
      TwoLarge (offThree ∪ E) ∧ ¬ RLarge (offThree ∪ E) 3 ∧
      ¬ VanDerWaerdenLarge (offThree ∪ E) ∧
      Disjoint offThree (E \ offThree) ∧ offThree ∪ (E \ offThree) = offThree ∪ E ∧
      ¬ TwoLarge offThree ∧ ¬ TwoLarge (E \ offThree) ∧
      TwoLarge (offTwo ∪ E) ∧ ¬ RLarge (offTwo ∪ E) 3 := by
  obtain ⟨E,hr,he,hs,hrec,ht,hn,hd,hu,ha,hb,ho,hr',ht'⟩ := syndetic_obstruction
  exact ⟨E,hr,he,(piecewise_equivalence cube hs.piecewise).mpr hrec,ht,hn,hd,hu,ha,hb,
    (piecewise_equivalence cube ho.piecewise).mpr hr',ht'⟩

theorem disproof (cube : CubeSeparation ArithmeticSystem) :
    ∃ S : Set ℕ, TwoLarge S ∧ ¬ RLarge S 3 := by
  obtain ⟨E, _, _, hp, hn, _⟩ := separation cube
  exact ⟨_,hp,hn⟩

theorem partition (cube : CubeSeparation ArithmeticSystem) :
    ∃ A B : Set ℕ, Disjoint A B ∧ TwoLarge (A ∪ B) ∧ ¬ TwoLarge A ∧ ¬ TwoLarge B := by
  obtain ⟨E, _, _, hp, _, _, hd, hu, ha, hb, _⟩ := separation cube
  exact ⟨_, _, hd, hu.symm ▸ hp, ha, hb⟩

/-- Corollary 4.5 via polynomial coordinates and regional proximality. -/
theorem corollary45 (coord : CoordinateInput) (hstr : StructureInput) :
    ∃ S : Set ℕ, TwoLarge S ∧ ¬ RLarge S 3 :=
  disproof (arithmetic_cubes coord (cubes_of_structure hstr))

/-- The associated failure of partition regularity uses the same inputs. -/
theorem not_partition_regular (coord : CoordinateInput) (hstr : StructureInput) :
    ∃ A B : Set ℕ, Disjoint A B ∧ TwoLarge (A ∪ B) ∧ ¬ TwoLarge A ∧ ¬ TwoLarge B :=
  partition (arithmetic_cubes coord (cubes_of_structure hstr))

end V4
end NilBohr
