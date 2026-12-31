module

public import PCoeff.LineageInstall
public import PCoeff.PeakReady

/-! # Finite-channel reduction of the prescribed-coefficient results -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lineage

open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy PMix.SectionMap Matrix
open PMix.Fixed.Peak PMix.Fixed.Clock PMix.Fixed.Radial.Plant PMix.Fixed.Return
open scoped Matrix
variable {n : ℕ}

open PMix.Fixed
open scoped Classical


def Available {π : Equiv.Perm (Fin (n+2))} (C : Ready π) (g : Bool) :=
  ∃ O : Origin C.row, O.CleanOrder g ∧ Sufficient C.toChanneled O C.margin

theorem available_insert (hk : 4 ≤ n+2) (i : Index (n+2)) {g : Bool}
    (h : Available (chosen hk i) g) :
    (sections hk i).Insert Set.univ g := by
  obtain ⟨O,hg,hO⟩ := h
  exact install (chosen hk i).toChanneled O (chosen hk i).margin i.property hg
    (chosen hk i).bd hO

theorem formula_at (hk : 4 ≤ n+2)
    (h : ∀ i, Available (chosen hk i) false) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Ioo 0 ε,
      Fixed.D (n+2) false u = Fixed.P (n+2) false u ∧
      Fixed.P (n+2) false u = pressureDim (sections hk) u :=
  formula (sections hk) (family hk) (member hk) hk (covers hk)
    (fun i ↦ available_insert hk i (h i))

theorem asymptotic_at (hk : 4 ≤ n+2)
    (L : Leading (sections hk)) (h : ∀ i ∈ L.good, Available (chosen hk i) true) :
    ∃ c : ℝ, 0 < c ∧ ∀ g, Expansion (n+2) (Fixed.P (n+2) g) c ∧
      Expansion (n+2) (Fixed.D (n+2) g) c := by
  obtain ⟨i,hi,_,he⟩ := minimum (sections hk) (family hk) (member hk) hk (covers hk)
    L (fun i hi ↦ available_insert hk i (h i hi))
  exact ⟨_,L.positive i hi,he⟩

end PMix.Lineage
