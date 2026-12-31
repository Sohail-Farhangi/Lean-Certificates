module

public import PCoeff.Regions
public import PCoeff.BackTile

/-! # Locating each portion of a cone in its tile of directions -/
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


open scoped Pointwise

theorem region_back [NeZero k] (w : Block r A J n) :
    region w ⊆ back (List.ofFn w) := by
  rintro _ ⟨z,hz,rfl⟩
  exact past_smul (show z ∈ past r (A++spell w) from hz.1) (inv_pos.mpr (rescale_pos w))

include C M hs in
theorem region_inside (w : Block r A J n) (hx : x ∈ region w) :
    total r x ∈ Set.Ioc (0:ℝ) 1 ∧ unitVec r x ∈ reverseTile w := by
  have : NeZero k := C.ne
  obtain ⟨z,hz,rfl⟩ := hx
  let l := A++spell w
  let y := product ℝ l *ᵥ z
  have hy : y ∈ bulk r := hz
  have h₁ : y ∈ cone r := interior_subset hy.1
  have h₂ : 0 < total r y := hy.2.1
  have h₃ : total r y < 1 := hy.2.2
  have hl := C.left.append (C.loop w)
  have he : undo l y = z := cancel' hl z
  have h₀ := rescale_pos w
  constructor
  · have ht := total_mono hl hs.1 h₁
    have hu := total_bound hl hs.1 h₁
    change total r (undo l y) ≤ Speed.length l * total r y at hu
    change total r y ≤ total r (undo l y) at ht
    rw [he] at hu ht
    rw [map_smul,smul_eq_mul]
    exact ⟨mul_pos (inv_pos.mpr h₀) (h₂.trans_le ht),(inv_mul_le_iff₀ h₀).mpr
      (hu.trans (mul_le_mul (rescale_ge C M w) h₃.le h₂.le h₀.le))⟩
  rw [unit_scale _ (inv_ne_zero h₀.ne')]
  refine ⟨unitVec r y,unit_base h₁ h₂,?_⟩
  change unitVec r (undo l ((total r y)⁻¹ • y)) = _
  rw [map_smul,he,unit_scale _ (inv_ne_zero h₂.ne')]

theorem region_open [NeZero k] (w : Block r A J n) : IsOpen (region w) :=
  ((bulk_open r).preimage (Matrix.toLin' (product ℝ (A++spell w))).continuous_of_finiteDimensional).smul₀
    (inv_ne_zero (rescale_pos w).ne')

theorem region_disjoint [NeZero k] (h : r.Valid) (hc : Clean (A++J)) (n : ℕ)
    (g : Cut r A J) :
    Pairwise (Function.onFun Disjoint (fun w : Block r A J n ↦ region w)) :=
  fun i j he ↦ (back_separate g h hc n he).mono (region_back i) (region_back j)

end Return

end PMix.Fixed
