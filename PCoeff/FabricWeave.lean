module

public import PCoeff.FabricRegroup

/-! # The seam rearrangement as a measurable equivalence -/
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


namespace Split
variable (D : Split f l h r w)

def weave : Strip w ≃ Strip r where
  toFun q := ⟨weaveRaw f l h r w q.val,D.send q.property⟩
  invFun q := ⟨unweaveRaw f l h r w q.val,D.from_edge q.property⟩
  left_inv q := by
    apply Subtype.ext
    change unweaveRaw f l h r w (weaveRaw f l h r w q.val) = q.val
    unfold weaveRaw
    split
    · rename_i hh
      simp [unweaveRaw,hh]
    rename_i hh
    have he : ¬ q.val.2 - w q.val.1 + r (l q.val.1) < h (l q.val.1) := by
      linarith only [hh,D.sum q.val.1]
    simp [unweaveRaw,he]
  right_inv q := by
    apply Subtype.ext
    change weaveRaw f l h r w (unweaveRaw f l h r w q.val) = q.val
    unfold unweaveRaw
    split
    · rename_i hh
      simp [weaveRaw,hh]
    rename_i hh
    have ht := D.sum (l.symm q.val.1)
    rw [Equiv.apply_symm_apply] at ht
    have he : ¬ q.val.2 - r q.val.1 + w (l.symm q.val.1) < h (f (l.symm q.val.1)) := by
      linarith
    simp [weaveRaw,he]

theorem weave_meas : Measurable D.weave := by
  have hm : Measurable (weaveRaw f l h r w) := by
    unfold weaveRaw
    have mf : Measurable (fun p : Fin k × ℝ ↦ f p.1) := (measurable_of_countable f).comp measurable_fst
    have ml : Measurable (fun p : Fin k × ℝ ↦ l p.1) := (measurable_of_countable l).comp measurable_fst
    exact Measurable.ite (measurableSet_lt measurable_snd ((measurable_of_countable h).comp mf))
      (mf.prodMk measurable_snd)
      (ml.prodMk ((measurable_snd.sub ((measurable_of_countable w).comp measurable_fst)).add
        ((measurable_of_countable r).comp ml)))
  exact (hm.comp measurable_subtype_coe).subtype_mk

end Split

end Fabric

end PMix.Fixed
