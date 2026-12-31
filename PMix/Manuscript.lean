module

public import PMix.Completed
public import PMix.TheoremA

/-! # Theorem A in the notation of the manuscript, for the completed measure -/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace PMix.Lebesgue

variable {k : ℕ}

/-- Lengths with mixing coefficient at least α for one order. -/
def P (π : Equiv.Perm (Fin k)) (g : Bool) (α : ℝ) :=
  lengths π g (fun T ↦ partialMixing T α)

/-- The same condition with the complementary common rigidity sequence. -/
def D (π : Equiv.Perm (Fin k)) (g : Bool) (α : ℝ) :=
  lengths π g (fun T ↦ partialMixing T α ∧ partialRigidity T (1 - α))

theorem union_P (π : Equiv.Perm (Fin k)) (g : Bool) :
    (⋃ α ∈ Ioo (0:ℝ) 1, P π g α) = lengths π g hasPM := by
  ext x
  constructor
  · intro h
    obtain ⟨α,⟨ha,hb⟩,hx,hg,hm⟩ := mem_iUnion₂.mp h
    exact ⟨hx,hg,α,ha,hb,(pm_iff (exchange_preserves π hx)).mpr hm⟩
  rintro ⟨hx,hg,α,ha,hb,hm⟩
  exact mem_iUnion₂.mpr ⟨α,⟨ha,hb⟩,hx,hg,(pm_iff (exchange_preserves π hx)).mp hm⟩

theorem union_D (π : Equiv.Perm (Fin k)) (g : Bool) :
    (⋃ α ∈ Ioo (0:ℝ) 1, D π g α) = lengths π g simultaneous := by
  ext x
  constructor
  · intro h
    obtain ⟨α,⟨ha,hb⟩,hx,hg,hm,hr⟩ := mem_iUnion₂.mp h
    have ht := exchange_preserves π hx
    exact ⟨hx,hg,α,ha,hb,(pm_iff ht).mpr hm,(pr_iff ht).mpr hr⟩
  rintro ⟨hx,hg,α,ha,hb,hm,hr⟩
  have ht := exchange_preserves π hx
  exact mem_iUnion₂.mpr ⟨α,⟨ha,hb⟩,hx,hg,(pm_iff ht).mp hm,(pr_iff ht).mp hr⟩

/-- The parameter union is inside Hausdorff dimension. The finite supremum
is over orders only. Set g = true to require genuine interior cuts. -/
theorem theoremA_completed (k : ℕ) (hk : 4 ≤ k) (g : Bool) :
    (⨆ π : Equiv.Perm (Fin k), dimH ((EuclideanSpace.equiv (Fin k) ℝ).symm ''
      (⋃ α ∈ Ioo (0:ℝ) 1, D π g α))) = ((k-1 : ℕ) : ℝ≥0∞) ∧
    (⨆ π : Equiv.Perm (Fin k), dimH ((EuclideanSpace.equiv (Fin k) ℝ).symm ''
      (⋃ α ∈ Ioo (0:ℝ) 1, P π g α))) = ((k-1 : ℕ) : ℝ≥0∞) := by
  simp only [union_D,union_P]
  exact PMix.theoremA k hk g

end PMix.Lebesgue
