module

public import PCoeff.PlantModel
public import PCoeff.PlantSchedule
public import PCoeff.BedCost

/-! # From sparse insertion to a dimension model -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))

open Radial.Plant Radial.Site Radial.Charts
variable {ι : Type} [Fintype ι] {p₀ ε : ℝ} (F : Free (gauge C M) p₀ ι)
  (S : ℕ → Option (Bundle (Gaps r A J))) {E : List ι → ℕ → List ι → Prop}

open Beds
variable (b : Bundle (Gaps r A J)) (Y : ℤ → Bundle (Gaps r A J))
  {Q D : ℕ → ℕ} {R : Set (ℕ × ℕ)} {Z : ℕ} (T : Layout (Beds.length Q) δ Z D R)


def TestsFor (S : ℕ → Option (Bundle (Gaps r A J))) (s : Set (Space k)) :=
  ∃ E : List ι → ℕ → List ι → Prop, PMix.Window.RareTest F.P E ∧
    ∀ ω, PMix.Window.Avoids E ω → output C M F S ω ∈ s

theorem insertion {s : Set (Space k)} {δ₀ : ℝ} (hδ : 0 < δ₀) (hY : (Set.range Y).Finite)
    (hQ : ∀ i, 0 < Q i) (hg : ∀ i j, i < j → 2*Q i ≤ Q j)
    (hp : a ≤ p₀) (he : 0 < ε)
    (h : ∀ {δ : ℝ} {Z D R}, 0 < δ → δ ≤ δ₀ →
      Layout (Beds.length Q) δ Z D R →
      TestsFor C M F (insertions b Y Q D R) s) :
    Nonempty (Model (charts C M hs hc) p₀ ε s) := by
  obtain ⟨B,hB,hcost⟩ := Beds.cost b Y hY (debit (gauge C M) p₀) rfl
  let d := min δ₀ (ε/B)
  have hd : 0 < d := lt_min hδ (div_pos he hB)
  obtain ⟨Z,D,R,T⟩ := arrange (L:=Beds.length Q)
    (fun i ↦ by have := hQ i; unfold Beds.length; omega)
    (fun i j hij ↦ by have := hg i j hij; unfold Beds.length; omega) hd
  obtain ⟨E,hr,ho⟩ := h hd (min_le_left _ _) T
  have hc' := (le_div_iff₀ hB).mp (show d ≤ ε/B from min_le_right _ _)
  obtain ⟨_,_,⟨T'⟩⟩ := plant_schedule C M hs hc F _ (Beds.finite_range b Y hY Q D R)
    hp he (fun n ↦ (hcost T n).trans (mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg n)))
  exact model_of_tests C M hs hc F _ T' hr he ho

end Return

end PMix.Fixed
