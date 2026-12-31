module

public import PCoeff.ShiningTarget
public import PCoeff.ShiningFamily

/-! # Reduction of the coefficient theorems to targets and leading channels -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lineage

open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy PMix.SectionMap Matrix
open PMix.Fixed.Peak PMix.Fixed.Clock PMix.Fixed.Radial.Plant PMix.Fixed.Return
open scoped Matrix
variable {n : ℕ}

open PMix.Fixed PMix.Fixed.Radial
open scoped Classical
variable {π : Equiv.Perm (Fin (n+2))} (S : Shining π) {u p : ℝ}


theorem formula_lit (hk : 4 ≤ n+2)
    (h : ∀ i, Reach (bright hk i)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Ioo 0 ε,
      Fixed.D (n+2) false u = Fixed.P (n+2) false u ∧
      Fixed.P (n+2) false u = pressureDim (lighted hk) u := by
  apply formula (lighted hk) (clans hk) (in_clans hk) hk (light_covers hk)
  intro i
  obtain ⟨O⟩ := origin_exists (bright hk i).standard
  exact from_target (bright hk i) hk i.property O O.always (h i)

theorem asymptotic_lit (hk : 4 ≤ n+2) (L : Leading (lighted hk))
    (h : ∀ i ∈ L.good, Reach (bright hk i) ∧
      ∃ O : Origin (bright hk i).row, O.CleanOrder true) :
    ∃ c : ℝ, 0 < c ∧ ∀ g, Expansion (n+2) (Fixed.P (n+2) g) c ∧
      Expansion (n+2) (Fixed.D (n+2) g) c := by
  have hi (i) (hi : i ∈ L.good) : (lighted hk i).Insert Set.univ true := by
    obtain ⟨hr,O,hO⟩ := h i hi
    exact from_target (bright hk i) hk i.property O hO hr
  obtain ⟨i,hi,_,he⟩ := minimum (lighted hk) (clans hk) (in_clans hk) hk
    (light_covers hk) L hi
  exact ⟨_,L.positive i hi,he⟩

end PMix.Lineage
