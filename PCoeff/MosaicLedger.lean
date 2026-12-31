module

public import PCoeff.MosaicCredit
public import PCoeff.MosaicIncrement

/-! # A conserved quantity for complete sweeps -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}

variable {G F : Set ℝ}


def ledger (p : Rows (Fin k)) (w : Fin k) (x z v : Fin k → ℝ) (d : ℝ)
    (L : List (Fin k)) :=
  bill p w x z v d L + ∑ j ∈ L.toFinset, fault p x v d j * z j

structure Prepared (p : Rows (Fin k)) (w : Fin k) (x v : Fin k → ℝ) (d : ℝ)
    (L : List (Fin k)) : Prop where
  pos : ∀ i, 0 < x i
  nonneg : 0 ≤ d
  span : 2*d ≤ x w
  small : ∀ i ∈ L, x i ≤ d
  calm : ∀ i ∈ L, quiet p w x v d i
  long : ∀ i, i ∉ L → 2*d ≤ x i

theorem Prepared.short (h : Prepared p w x v d L) : d ≤ x w := by
  linarith only [h.nonneg,h.span]

namespace Sweep
variable (h : Sweep p w i L l)
include h

theorem settled (hx : Prepared p w x v d (i::L)) :
    Prepared p w (product ℝ l *ᵥ x) (product ℝ l *ᵥ v) d L := by
  have hw : Widths l (product ℝ l *ᵥ x) x := h.walk.width_iff.mpr ⟨hx.pos,rfl⟩
  refine ⟨hw.positive,hx.nonneg,hx.span.trans (width_mono hw _),?_,?_,?_⟩
  · intro j hj
    rw [h.other (h.ne (List.mem_append_left _ hj))]
    exact hx.small _ (List.mem_cons_of_mem _ hj)
  · intro j hj
    have ha : j ∈ L++[w] := List.mem_append_left _ hj
    have hb := h.promoted hx.pos ha
    unfold tip at hb
    have hl : position p.top x i + d ≤ gate p j x d := by
      unfold gate; linarith only [hb,hx.pos i]
    unfold quiet
    rw [h.gate_add ha]
    exact h.quiet_tail hx.pos hx.nonneg hx.short hl (add_le_add_left (h.rail.top_le hx.pos j) d)
      (hx.calm _ (List.mem_cons_of_mem _ hj))
  · intro j hj
    by_cases he : j = i
    · subst j
      rw [h.shear,Pi.add_apply,Pi.smul_apply,smul_eq_mul,show atom i i = 1 by simp [atom],mul_one]
      exact (hx.span.trans (depth (L := L) hx.pos)).trans (le_add_of_nonneg_left (hx.pos i).le)
    exact (hx.long _ (by simp [he,hj])).trans (width_mono hw _)

end Sweep

end Mosaic

end PMix.Fixed
