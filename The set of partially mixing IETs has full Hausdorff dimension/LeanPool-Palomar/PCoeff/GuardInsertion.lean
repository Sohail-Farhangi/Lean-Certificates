module

public import PCoeff.GuardTarget

/-! # Achieving the target along every inserted tape -/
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


include T in
theorem inserted_achieves {u : ℝ} (ha : Aim Y u) (ω : ℕ → ι) :
    Achieves (expand F (insertions b Y Q D R) ω) u :=
  achieves_target Y ha (realizes b Y T (fun j ↦ F.item (ω j)))
    (build_eq F (insertions b Y Q D R) ω)

end Return

end PMix.Fixed
