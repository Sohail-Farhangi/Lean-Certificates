module

public import PCoeff.WordCover
public import PCoeff.WordTest

/-! # Counting boundary errors with exactly one complementary word -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure

variable {ι : Type*} {B A : Language ι} {bad : ∀ j, Set (Word ι (2*j+1))}
namespace Gauge
open Finset
variable (G : Gauge ι) {p : ℝ}


def Z (A : Language ι) (p : ℝ) (n : ℕ) := G.mass (A n) p
def toll (bad : ∀ j, Set (Word ι (2*j+1))) (p : ℝ) (j : ℕ) :=
  2 * G.K * G.mass (bad j) p

theorem edge_mass (hp : p ∈ Icc G.a G.b) {j n : ℕ} (hj : j ∈ range ((n+1)/2)) :
    G.mass (edge A bad n j) p ≤ G.toll bad p j * G.Z A p (n-(2*j+1)) := by
  have hm := mem_range.mp hj
  apply (G.mass_union hp _ _).trans
  apply (add_le_add (G.mass_join hp (by omega) _ _) (G.mass_join hp (by omega) _ _)).trans
  unfold toll Z
  exact le_of_eq (by ring)

theorem edge_bound (h : Test B A bad) (hp : p ∈ Icc G.a G.b) (n : ℕ) :
    G.Z A p n - G.Z B p n ≤
      ∑ j ∈ range ((n+1)/2), G.toll bad p j * G.Z A p (n-(2*j+1)) := by
  apply sub_le_iff_le_add'.mpr
  refine (G.mass_subset hp (h.charge n)).trans ((G.mass_union hp _ _).trans ?_)
  exact add_le_add le_rfl ((G.mass_cover hp _ _).trans (sum_le_sum fun _ hj ↦ G.edge_mass hp hj))

theorem lower_mul (h : Test B A bad) (hp : p ∈ Icc G.a G.b) (m n : ℕ) :
    G.Z B p m * G.Z B p n ≤ G.Z B p (m+n) :=
  G.mass_lower hp (fun u hu v hv ↦ h.safe u v hu hv)

theorem upper_mul (h : Test B A bad) (hp : p ∈ Icc G.a G.b) (m n : ℕ) :
    G.Z A p (m+n) ≤ G.K * G.Z A p m * G.Z A p n :=
  G.mass_upper hp h.necessary

end Gauge
end Pressure
end PMix.Fixed
