module

public import PCoeff.FutureWord
public import PCoeff.PastWord

/-! # Continuity of the two projective coordinates along symbolic limits -/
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

open Tape
variable {ξ ζ : Tape.Path (Gaps r A J)} {s t : ℤ}

variable {Ω : Type*} {F : Filter Ω} {Z : Ω → Tape.Path (Gaps r A J)}
  (h : ∀ i, ∀ᶠ v in F, Z v i = ξ i)
include h


theorem part_limit (i : ℤ) (n : ℕ) : ∀ᶠ v in F, part (Z v) i n = part ξ i n := by
  filter_upwards [eventually_all.mpr fun j : Fin n ↦ h (i+j.val)] with v hv
  exact funext hv

theorem future_cont (i : ℤ) :
    Tendsto (fun v ↦ future C (Z v) i) F (𝓝 (future C ξ i)) := by
  let : TopologicalSpace (Gaps r A J) := ⊥
  let : DiscreteTopology (Gaps r A J) := ⟨rfl⟩
  obtain ⟨_,_,hD,hb,H⟩ := front_rate C
  apply ((C.br.continuous_code H hD hb).tendsto (fun j : ℕ ↦ ξ (i+j))).comp
    (f := fun v (j : ℕ) ↦ Z v (i+j))
  exact tendsto_pi_nhds.mpr fun j ↦ tendsto_const_nhds.congr' ((h (i+j)).mono fun _ e ↦ e.symm)

theorem past_cont (i : ℤ) :
    Tendsto (fun v ↦ pastAt C hs (Z v) i) F (𝓝 (pastAt C hs ξ i)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n,hn⟩ := ((exp_decay (extent A)
    (neg_pos.mpr (log_neg C.ratio_mem.1 C.ratio_mem.2))).eventually
    (gt_mem_nhds hε)).exists
  filter_upwards [part_limit h (i-n) n] with v hv
  rw [dist_eq_norm]
  have he := past_tile C hs (Z v) i n
  rw [rearWord,hv] at he
  exact lt_of_le_of_lt (reverse_diam C hs _ _ he _ (past_tile C hs ξ i n)) hn

end Return

end PMix.Fixed
