module

public import PMix.BlockLaw

/-! # Consecutive blocks have uniform normalized spectral expansions -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter
open scoped Classical InnerProductSpace
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


def shifted (p : ℕ) (I : Fin (n+2)) (l j : ℕ) : Set ℝ :=
    ⋃ a ∈ range l, (P.level p).floorSet I (j+a)

theorem shift_meas (hj : u + l ≤ P.clock p I) : MeasurableSet (P.shifted p I l u) := by
  refine Finset.measurableSet_biUnion _ fun a ha ↦ (P.level p).floor_meas ?_
  exact (Nat.add_lt_add_left (mem_range.mp ha) u).trans_le hj

theorem shift_eq (hj : u + l ≤ P.clock p I) :
    rep (evenOrder n) P.norm (up u) (event (P.blockSet p I l)) =
      event (P.shifted p I l u) := by
  have hb : P.blockSet p I l ⊆ Set.Ico 0 1 := by
    apply Set.iUnion₂_subset
    intro a _
    have he := (P.level p).path.level_base (even_valid _) (P.level p).cut I a
    rwa [base,P.norm.2] at he
  apply transport _ _ _ (P.block_meas (by omega)) (P.shift_meas hj) hb
  simp only [blockSet,shifted,Stage.floorSet,Rauzy.level,Set.image_iUnion,← even_iet,
    Function.iterate_add,Set.image_comp]


theorem shift_disj (hj : u + l ≤ P.clock p I) (h : 2*l ≤ u) :
    Disjoint (P.shifted p I l u) (P.blockSet p I (2*l)) := by
  apply Set.disjoint_left.mpr
  intro y hy hz
  obtain ⟨a,ha,ha'⟩ := Set.mem_iUnion₂.mp hy
  obtain ⟨b,hb,hb'⟩ := Set.mem_iUnion₂.mp hz
  have h₁ := mem_range.mp ha
  have h₂ := mem_range.mp hb
  exact Set.disjoint_left.mp ((P.level p).path.level_disjoint (even_valid _) (P.level p).cut
    (i:=I) (j:=I) (show u+a < P.clock p I by omega) (show b < P.clock p I by omega)
    (fun he ↦ (show u+a ≠ b by omega) (Prod.mk.inj he).2)) ha' hb'

end PMix.Reversal.Chain
