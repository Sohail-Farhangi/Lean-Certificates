module

public import PCoeff.PacketAssemble

/-! # Ordinary wings with fixed roof and dimension costs before choosing the growth rate -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Thread
open PMix.Tree PMix.Window Radial Radial.Plant LocalTest PMix.Rauzy PMix.Marker
open Return Suspend Tape Pressure Deck Peak PMix.Wedge
open Real (exp)
open Mosaic.Bridge
variable {p : ℕ} {π : Equiv.Perm (Fin (p+2))} (S : Shining π) {K L T ρ : ℝ} {n : ℕ}

theorem counted_wings :
    ∃ K L C : ℝ, 0 < K ∧ 0 < L ∧ 0 < C ∧ ∀ T : ℝ, 0 < T → ∀ N : ℕ,
      ∃ n ≥ N, ∃ W : Wings S K L T n, ∀ j, Nonempty (Representatives W C j) := by
  obtain ⟨K,ρ,hk,hp,_,ha⟩ := S.base.sustain S.cut S.margin S.label.axis
    S.unflat S.clean S.lit S.four
  refine ⟨K,_,Pack.entropy (gauge S.cut S.margin) K,hk,
    loss_pos S.cut S.standard S.clean S.margin hk hp,Pack.entropy_pos _ hk,fun T ht N ↦ ?_⟩
  obtain ⟨n,hn,ι,η,f,g,D,δ,hw,hf⟩ := ha T N
  exact ⟨n,hn,assemble_counted S D hk ht hw hf⟩

end Thread

end PMix.Fixed
