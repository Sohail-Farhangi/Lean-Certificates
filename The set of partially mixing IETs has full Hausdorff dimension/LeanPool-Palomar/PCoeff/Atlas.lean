module

public import PCoeff.AssembleBoxes

/-! # Uniformly small covers from word families of bounded pressure mass -/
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


structure Atlas (G : Gauge α) (d : ℕ) where
  C : ℝ
  H : ℝ
  pos : 0 < C
  ge : 1 ≤ H
  tile : ∀ {n}, Word α n → Set (Space d)
  Q : ∀ {n} (w : Word α n), Box (tile w) H C (G.roof n w)

variable (T : Atlas G d) {B : ℝ}

theorem countable_words (G : Gauge α) (n : ℕ) : Countable (Word α n) := by
  have h := (G.all_summable (right_mem_Icc.mpr G.ab.le) n).countable_support
  rw [Function.support_eq_univ (fun w ↦ (G.wt_pos _ w).ne')] at h
  exact Set.countable_univ_iff.mp h

theorem Atlas.sheet (hd : 1 ≤ d) (hp : p ∈ Icc G.a G.b)
    (ht : 0 ≤ Section.rhs (k:=d) p)
    (E : Set (Word α n)) (hw : G.mass E p ≤ B) (hs : s ⊆ ⋃ i : E, T.tile i.val) :
    Nonempty (Sheet s (Section.rhs (k:=d) p) (budget d T.H T.C p * B)
      (4 * scale (n*G.z))) := by
  have : Countable (Word α n) := countable_words G n
  refine assemble hd T.ge T.pos ht (fun i : E ↦ T.Q i.val) ?_ ?_
    (fun i ↦ G.large n i.val) hs
  · exact (G.all_summable hp n).subtype (· ∈ E)
  exact (tsum_subtype E (G.wt p)).le.trans hw

end Upper

end Radial

end PMix.Fixed
