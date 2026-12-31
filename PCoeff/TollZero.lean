module

public import PCoeff.Carry

/-! # An ambiguity of fixed radius has vanishing cost -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure

namespace Gauge
open Real
open scoped Classical
variable {ι : Type*} (G : Gauge ι) {p q : ℝ} {m n : ℕ}


variable {X : Type*} {W : ℝ → Window ι X}

theorem toll_zero (hp : p ∈ Icc G.a G.b)
    (hs : ∀ n w, ∀ᶠ u in 𝓝[>] (0:ℝ), w ∈ (W u).safe n) (j : ℕ) :
    Tendsto (fun u ↦ G.toll (W u).bad p j) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hr := G.all_summable hp (2*j+1)
  have ht : Tendsto (fun u ↦ G.mass ((W u).bad j) p) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun b hb ↦ .of_forall
      fun _ ↦ hb.trans_le (G.mass_nn _ _),fun ε he ↦ ?_⟩
    obtain ⟨F,hF⟩ := (hr.hasSum.eventually (lt_mem_nhds (sub_lt_self _ he))).exists
    filter_upwards [(eventually_all_finset F).mpr (fun w _ ↦ hs _ w)] with u hu
    let E := (W u).bad j
    have hh : ∀ w ∈ F, w ∉ E := by
      intro w hw hn
      obtain ⟨x,i,h,hx⟩ := hn.1
      exact hu w hw x i h j (by omega) hx
    have hS := (G.sums hp E).hasSum
    have hle : (∑ w ∈ F, G.wt p w) + G.mass E p ≤
        ∑' w : Word ι (2*j+1), G.wt p w := by
      apply le_of_tendsto (hS.const_add (∑ w ∈ F, G.wt p w))
      filter_upwards [eventually_ge_atTop F] with S hS'
      have hl := Finset.sum_le_sum_of_subset_of_nonneg hS'
        (f:=fun w ↦ G.wt p w - G.term E p w)
        (fun w _ _ ↦ sub_nonneg.mpr (G.term_le E p w))
      rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib] at hl
      have he' : ∑ w ∈ F, G.term E p w = 0 :=
        Finset.sum_eq_zero fun w hw ↦ indicator_of_notMem (hh w hw) _
      exact (by linarith only [hl,he',hr.sum_le_tsum S (fun w _ ↦ (G.wt_pos p w).le)])
    change G.mass E p < ε
    apply lt_of_add_lt_add_left (a:=∑ w ∈ F, G.wt p w)
    exact hle.trans_lt (sub_lt_iff_lt_add.mp hF)
  simpa only [mul_zero,toll] using ht.const_mul (2*G.K)

end Gauge
end Pressure
end PMix.Fixed
