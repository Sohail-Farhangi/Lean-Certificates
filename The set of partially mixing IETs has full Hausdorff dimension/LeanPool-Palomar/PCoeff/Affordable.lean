module

public import PCoeff.WordTilt
public import PCoeff.Distortion
public import PCoeff.EdgeSum

/-! # Verifiable finite tests for the entire strip of exponents -/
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


/-- The smallest denominator is at exponent b; the largest toll is at a. -/
structure Affordable (G : Gauge ι) (B : Language ι)
    (bad : ∀ j, Set (Word ι (2*j+1))) : Prop where
  pos : ∀ n, 0 < G.Z B G.b n
  cost : ∀ N, ∑ j ∈ range N, G.toll bad G.a j / G.Z B G.b (2*j+1) ≤ 1/2

theorem mass_mono (hp : p ∈ Icc G.a G.b) {q} (hq : q ∈ Icc G.a G.b)
    (hle : p ≤ q) {n} (E : Set (Word ι n)) : G.mass E q ≤ G.mass E p := by
  apply (G.sums hq E).tsum_le_tsum _ (G.sums hp E)
  intro w
  by_cases hw : w ∈ E
  · simp only [term,indicator_of_mem hw]
    exact G.mono_wt hle w
  simp [term,hw]

theorem toll_nn (bad : ∀ j, Set (Word ι (2*j+1))) (p : ℝ) (j : ℕ) :
    0 ≤ G.toll bad p j := mul_nonneg
  (mul_nonneg (by norm_num) (zero_le_one.trans G.K_ge)) (G.mass_nn _ _)

theorem boundary (h : Test B A bad) (hc : G.Affordable B bad) (hp : p ∈ Icc G.a G.b) :
    Boundary (G.Z A p) (G.Z B p) (G.toll bad p) := by
  have ha := Set.left_mem_Icc.mpr G.ab.le
  have hb := Set.right_mem_Icc.mpr G.ab.le
  have hs (n) := G.mass_subset hp (h.subset n)
  have hd (n) := G.mass_mono hp hb hp.2 (B n)
  refine ⟨?_,hs,fun n ↦ (hc.pos n).trans_le (hd n),G.lower_mul h hp,
    G.edge_bound h hp,G.toll_nn _ _,?_⟩
  · have he := G.edge_bound h hp 0
    norm_num at he
    exact le_antisymm he (hs _)
  intro N
  apply le_trans _ (hc.cost N)
  apply sum_le_sum
  intro j _
  have ht : G.toll bad p j ≤ G.toll bad G.a j :=
    mul_le_mul_of_nonneg_left (G.mass_mono ha hp hp.1 (bad j))
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (zero_le_one.trans G.K_ge))
  exact (div_le_div_of_nonneg_left (G.toll_nn bad p j) (hc.pos _) (hd _)).trans
    (div_le_div_of_nonneg_right ht (hc.pos _).le)

end Gauge
end Pressure
end PMix.Fixed
