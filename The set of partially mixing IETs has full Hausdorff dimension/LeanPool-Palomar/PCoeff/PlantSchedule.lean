module

public import PCoeff.PlantCap
public import PCoeff.PlantAll

/-! # From a bound on the prefix cost to a geometric schedule -/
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


theorem plant_schedule (hf : (Set.range S).Finite) (hp : a ≤ p₀) (he : 0 < ε)
    (hb : ∀ n : ℕ, ∑ j ∈ Finset.range n, debit (gauge C M) p₀ (S j) ≤ ε * n) :
    ∃ W B : ℝ, Nonempty (Radial.Charts.Schedule (charts C M hs hc) (sites F S) p₀ ε W B) := by
  let T := charts C M hs hc
  let U := stock F S
  obtain ⟨B,hB,hl,hr⟩ := cap F S hf
  obtain ⟨W,hW,h⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (all_separated C M F S (stock_finite F S hf) (T.C * 2))).exists
  refine ⟨W,B,⟨_,tariff F S hp,hb,he.le,⟨garden C U,garden_inner C U,
    Set.mem_insert _ _,?_,hr,h⟩,hW,hB,hl⟩⟩
  intro i b z hz
  let w := collect (sites F S i) b
  have hw : w ∈ U := in_stock F S i b
  have hm := (width_apply C w.word (garden_inner C U hz)).2
  exact Or.inr (Set.mem_iUnion₂.mpr ⟨w,hw,tile_island C w hm⟩)

end Return

end PMix.Fixed
