module

public import PCoeff.PlantFades
public import PCoeff.PlantSafe
public import PCoeff.PlantInsertion

/-! # Supplying arbitrarily large padded dictionaries to the insertion argument -/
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

variable {u : ℝ} (H : Detector r A J)


open Beds
def offers {m : ℕ} (F : Free (gauge C M) p₀ ι) (U : Finset (Block r A J m)) :=
  F.len = m ∧ ∀ w ∈ U, ∃ i, List.ofFn (F.item i).word = List.ofFn w

def plantable (s : Set (Space k)) :=
  ∃ (b : Bundle (Gaps r A J)) (Y : ℤ → Bundle (Gaps r A J)) (Q : ℕ → ℕ) (d : ℝ),
    (Set.range Y).Finite ∧ (∀ i, 0 < Q i) ∧ (∀ i j, i < j → 2*Q i ≤ Q j) ∧ 0 < d ∧
    ∀ {δ : ℝ} {Z D R}, 0 < δ → δ ≤ d →
      Layout (Beds.length Q) δ Z D R →
      TestsFor C M F (insertions b Y Q D R) s

theorem plantable_model {s : Set (Space k)} (h : plantable C M F s)
    (hp : a ≤ p₀) (he : 0 < ε) :
    Nonempty (Model (charts C M hs hc) p₀ ε s) := by
  obtain ⟨b,Y,Q,d,hY,hQ,hg,hd,hf⟩ := h
  exact insertion C M hs hc F b Y hd hY hQ hg hp he hf

def supplied (u p : ℝ) (s : Set (Space k)) :=
  ∃ q : ℕ, 0 < q ∧ ∀ᶠ n in atTop, ∃ U : Finset (Block r A J (n*q)),
    ↑U ⊆ (window C hs H u).safe (n*q) ∧
    ∀ {ι : Type} [Fintype ι] (F : Free (gauge C M) p ι), offers C M F U →
      (∀ i, F.item i ∈ Plant.safe (window C hs H u)) → plantable C M F s

end Return

end PMix.Fixed
