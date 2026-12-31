module

public import PCoeff.PacketCone
public import PCoeff.DeckShapes

/-! # Weighted overlap of shape-indexed cylinders -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Deck
open PMix.Tree PMix.Fixed.Pressure PMix.Fixed.Radial.Plant Real
open scoped Classical
variable {α ι η : Type} [Fintype ι] [Fintype η] {n m : ℕ} {G : Gauge α} {C R ρ : ℝ}

namespace Pack
open PMix.Rauzy Return
variable {k : ℕ} {r : Rows (Fin k)} {A J : List (Arrow (Fin k))}
  (D : Pack G C ρ n ι η) (P : Return.Cut r A J)
  {b : ℝ} {V : Margin r A J b}

variable (Q : Pack (gauge P V) C ρ n ι η)
  {v w : List (ι ⊕ η)} {μ : Measure (Fin k → ℝ)}


include P in
theorem unequal {i j : ℕ} (u : Block r A J i) (w : Block r A J j)
    (he : i = j) (hu : List.ofFn u ≠ List.ofFn w) :
    Disjoint (cone u) (cone w) := by
  subst j
  exact cone_disjoint P fun h ↦ hu (congrArg List.ofFn h)

theorem separate (he : v.map tag = w.map tag) (h : v ≠ w) :
    Disjoint (cone (Q.join v)) (cone (Q.join w)) := by
  apply unequal P _ _ (Q.parse he).1
  rw [Q.join_list,Q.join_list]
  exact fun hw ↦ h ((Q.parse he).2 hw)

theorem budget [IsFiniteMeasure μ] (hu : μ.real univ ≤ 1)
    (s : Finset (List (ι ⊕ η))) (hl : ∀ w ∈ s, w.length = m) :
    ∑ w ∈ s, μ.real (cone (Q.join w)) ≤ 2^m := by
  conv_rhs => rw [← mul_one ((2:ℝ)^m)]
  apply by_shapes s (fun w ↦ w.map tag) _ (fun _ ↦ measureReal_nonneg)
    (fun i hi ↦ (List.length_map _).trans (hl i hi)) zero_le_one
  intro a
  rw [← measureReal_biUnion_finset]
  · exact (measureReal_mono (subset_univ _)).trans hu
  · exact fun i hi j hj hij ↦ Q.separate P
      ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) hij
  exact fun _ _ ↦ (cone_open P _).measurableSet

end Pack
end Deck

end PMix.Fixed
