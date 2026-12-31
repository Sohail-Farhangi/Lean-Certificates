module

public import PCoeff.MosaicOptimal
public import PCoeff.MosaicSingle

/-! # Uniform exactness of the tuned central gap -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
open Return Radial Radial.Plant PMix.SectionMap PMix.Marker PMix.Fixed.Pencil
open Thread Thread.Wings Peak PMix.Lineage Tape
variable {p n m : ℕ} {π : Equiv.Perm (Fin (p+2))} {S : Shining π}
  {x y z v f τ : Space (p+2)} {s t u a c d D R M δ K L T : ℝ} {i j : Fin (p+2)}


abbrev Shaft (S : Shining π) := Bridge S.row S.L S.R S.label

namespace Bridge
variable (Z : Shaft S)

def center (n : ℕ) : Box S := singleGap S (Z.gap n)

theorem uniform (R : ℝ) :
    ∃ z : Space (p+2), Varied S.label.b z ∧ ∃ D : ℝ, ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n : ℕ in atTop, ∀ x ∈ slice S.R, ∀ y ∈ source S.row S.L, ∀ u : ℝ,
      n * u ≤ R → Clear S.row S.label.b z D δ (Z.head x) →
      Z.target n x y u → Exact (Z.center n) x y u := by
  obtain ⟨τ,hτ⟩ := varied S.label.axis S.unflat
  let z := height S.row τ
  let D := cap S.L (rate S.row S.label.b Z.front S.L) (R * rate S.row S.label.b Z.front S.L)
  refine ⟨z,hτ,D,fun δ hδ ↦ ?_⟩
  have hbnd (j) : |z j| ≤ ‖z‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ _
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_gt_atTop D),
    ht.eventually (eventually_gt_atTop (2*((1+D)*‖z‖)*D / δ))] with n hn hN hN' x hx y hy u hu he hh
  exact exact_gap (Z.wins S.cut S.standard hx hn hh)
    (fun _ hd ↦ Z.optimal S.cut S.standard S.bent S.swept hτ (norm_nonneg z) hbnd
      rfl hn hN ((div_lt_iff₀ hδ).mp hN') hx hy he hu hh hd)
end Bridge

end Mosaic

end PMix.Fixed
