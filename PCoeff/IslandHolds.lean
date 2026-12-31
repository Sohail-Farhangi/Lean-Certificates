module

public import PCoeff.IslandCenter

public import PCoeff.GuardInsertion
public import PCoeff.ClockStages
public import PCoeff.ClockLevels

/-! # Exact rigidity coefficient from a single-copy insertion -/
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

open PMix.Fixed.Clock
variable {P : ℕ → ℕ} (V : Islands.Layout Q P Z)
variable (O : PMix.Fixed.Clock.Origin r) {u : ℝ}


include V hs in
theorem island_holds (ha : Aim Y u) (ω : ℕ → ι)
    (hm : PM (O.old (output C M F (Islands.plan Y Q P) ω)) u) :
    output C M F (Islands.plan Y Q P) ω ∈ O.levels u := by
  have : NeZero k := C.ne
  let ξ := expand F (Islands.plan Y Q P) ω
  have hx := slice_normal C (show C.br.code ξ ∈ slice J from C.br.code_mem_base _)
  refine ⟨hx,hm,?_⟩
  refine pr_achieved C hs O.valid O.absolute (O.normalized hx)
    (code_travel C ξ) ⟨O.path,O.walk,?_⟩ hm (achieves_target Y ha
      (Islands.realizes Y V (F.item ∘ ω)) (build_eq F (Islands.plan Y Q P) ω))
  rw [code_zero]
  rfl

end Return

end PMix.Fixed
