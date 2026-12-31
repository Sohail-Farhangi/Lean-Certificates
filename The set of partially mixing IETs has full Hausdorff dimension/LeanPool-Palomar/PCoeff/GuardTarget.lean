module

public import PCoeff.GuardPR
public import PCoeff.PlantCopies
public import PCoeff.PlantCode

/-! # Transferring finite guards from a two-sided target to the original tape -/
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


variable {ξ : ℕ → Gaps r A J} {u : ℝ}

def Aim (u : ℝ) :=
  ∀ᶠ a in 𝓝[>] u, ∃ l : ℤ, ∃ m n : ℕ, ∃ w : Block r A J n,
    guard a w ∧ patch Y l m = List.ofFn w

theorem achieves_target {W : ℕ → Bundle (Gaps r A J)} {v : ℕ → ℕ}
    (ha : Aim Y u) (h : LimitAt W v Y) (hw : Writes W ξ) : Achieves ξ u := by
  filter_upwards [ha] with a h'
  obtain ⟨l,m,n,w,hg,he⟩ := h'
  refine ⟨n,w,hg,(recurs h hw l m).mono ?_⟩
  intro j hj
  rw [he,List.length_ofFn,PMix.Window.segment,flat_word] at hj
  exact List.ofFn_injective hj

end Return

end PMix.Fixed
