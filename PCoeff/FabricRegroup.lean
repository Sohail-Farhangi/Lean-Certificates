module

public import PCoeff.FabricCycles

/-! # Regrouping upper and lower pieces by independent permutations -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {a b i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

variable {h r : Fin k → ℝ} {f l : Equiv.Perm (Fin k)} {w : Fin k → ℝ}


def weaveRaw (f l : Equiv.Perm (Fin k)) (h r w : Fin k → ℝ) (q : Fin k × ℝ) :=
  if q.2 < h (f q.1) then (f q.1,q.2) else (l q.1,q.2-w q.1+r (l q.1))

def unweaveRaw (f l : Equiv.Perm (Fin k)) (h r w : Fin k → ℝ) (q : Fin k × ℝ) :=
  if q.2 < h q.1 then (f.symm q.1,q.2) else (l.symm q.1,q.2-r q.1+w (l.symm q.1))

structure Split (f l : Equiv.Perm (Fin k)) (h r w : Fin k → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ h i
  cap : ∀ i, h i ≤ r i
  sum : ∀ i, w i = h (f i) + r (l i) - h (l i)

namespace Split
variable (D : Split f l h r w)
include D

theorem send {q : Fin k × ℝ} (hq : q.2 ∈ Ico 0 (w q.1)) :
    (weaveRaw f l h r w q).2 ∈ Ico 0 (r (weaveRaw f l h r w q).1) := by
  unfold weaveRaw
  split
  · rename_i he
    exact ⟨hq.1,he.trans_le (D.cap _)⟩
  rename_i he
  constructor <;> dsimp <;> linarith only [he,hq.2,D.sum q.1,D.nonneg (l q.1)]

theorem from_edge {q : Fin k × ℝ} (hq : q.2 ∈ Ico 0 (r q.1)) :
    (unweaveRaw f l h r w q).2 ∈ Ico 0 (w (unweaveRaw f l h r w q).1) := by
  unfold unweaveRaw
  split
  · rename_i he
    have hv := D.sum (f.symm q.1)
    rw [Equiv.apply_symm_apply] at hv
    exact ⟨hq.1,he.trans_le (by linarith only [hv,D.cap (l (f.symm q.1))])⟩
  rename_i he
  have hv := D.sum (l.symm q.1)
  rw [Equiv.apply_symm_apply] at hv
  constructor <;> dsimp <;> linarith only [he,hq.2,hv,D.nonneg (f (l.symm q.1))]

end Split

end Fabric

end PMix.Fixed
