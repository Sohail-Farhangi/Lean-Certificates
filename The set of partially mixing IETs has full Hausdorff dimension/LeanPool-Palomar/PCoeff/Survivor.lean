module

public import PCoeff.AvoidBlocks
public import PCoeff.Atlas

/-! # Dimension of the survivor set of any removable list -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

namespace Upper
open Real Metric
open scoped Classical
variable {H C r b t : ℝ} {s : Set (Space d)} {ι : Type*} [Fintype ι]

open Pressure
variable {α : Type} {G : Gauge α} {n m : ℕ} {p : ℝ}


variable (T : Atlas G d) {B : ℝ}

theorem scales_zero (h : 0 < n) (G : Gauge α) :
    Tendsto (fun i : ℕ ↦ 4*scale (((i*n:ℕ):ℝ) * G.z)) atTop (𝓝 0) := by
  have ht : Tendsto (fun i : ℕ ↦ (i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun i : ℕ ↦ 2 * (((i*n:ℕ):ℝ) * G.z)) atTop atTop := by
    simp only [Nat.cast_mul]
    exact Tendsto.const_mul_atTop (by norm_num)
      ((ht.atTop_mul_const (by positivity : (0:ℝ)<n)).atTop_mul_const G.zpos)
  have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hh).const_mul 4
  simpa only [Function.comp_apply,mul_zero,scale,neg_mul] using he

def Atlas.survivor (E : Set (Word α n)) : Set (Space d) :=
  {y | ∃ x : ℕ → α, (∀ m, y ∈ T.tile (tail x 0 m)) ∧ (∀ j, tail x j n ∈ E)}

theorem Atlas.survivor_dim (hd : 1 ≤ d) (hp : p ∈ Icc G.a G.b)
    (ht : 0 ≤ Section.rhs (k:=d) p) (hn : 0 < n) (E : Set (Word α n))
    (hb : G.K * G.mass E p ≤ 1) :
    dimH (T.survivor E) ≤ ENNReal.ofReal (Section.rhs (k:=d) p) := by
  refine Sheet.dimension (B:=budget d T.H T.C p*1) ht (scales_zero hn G)
    (fun i ↦ Classical.choice (T.sheet hd hp ht _ (blocks_mass hp E hb i) ?_))
  rintro y ⟨x,hx,h⟩
  exact mem_iUnion.mpr ⟨⟨_,tail_blocks x E h i⟩,hx _⟩

end Upper

end Radial

end PMix.Fixed
