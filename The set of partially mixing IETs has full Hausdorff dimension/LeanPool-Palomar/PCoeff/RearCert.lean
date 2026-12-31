module

public import PCoeff.RearStep

/-! # A finite certificate for each integer relation in the infinite past -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lineage

open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy PMix.SectionMap Matrix
open PMix.Fixed.Peak PMix.Fixed.Clock PMix.Fixed.Radial.Plant PMix.Fixed.Return
open scoped Matrix
variable {n : ℕ}

open PMix.Fixed PMix.Fixed.Beds PMix.Fixed.Radial
variable {π : Equiv.Perm (Fin (n+2))} (C : Channeled π) (O : Origin C.row)
  {a p u : ℝ} {ι : Type} [Fintype ι]

open PMix.Fixed.Tape
namespace Rear
variable (B : Fixed.Absolute.Frame C.row) (Y : ℤ → Parcel C)


def past (Y : ℤ → Parcel C) (i : ℤ) (m : ℕ) := word (fun j ↦ Y (i+j)) m

theorem steps (i : ℤ) (m : ℕ) :
    ∃ t : ℝ, 0 < t ∧ row C B Y (i+m) = t •
      (row C B Y i ᵥ* multiply (act C B) (past C Y i m)) := by
  induction m with
  | zero => exact ⟨1,one_pos,by simp [past,word,multiply]⟩
  | succ m ih =>
    obtain ⟨t,ht,he⟩ := ih
    obtain ⟨s,hs,hf⟩ := step C B Y (i+m)
    refine ⟨s*t,mul_pos hs ht,?_⟩
    rw [Nat.cast_succ,← add_assoc,hf,he,smul_vecMul,smul_smul,
      show past C Y i (m+1) = past C Y i m ++ [Y (i+m)] from rfl,multiply_append,
      ← vecMul_vecMul,show multiply (act C B) [Y (i+m)] = act C B (Y (i+m)) from Matrix.mul_one _]

def certified (i : ℤ) : Prop :=
  ∀ v : Row B.dim, Grid v → v ≠ 0 → ∃ m : ℕ,
    Signed (multiply (act C B) (past C Y (i-m) m) *ᵥ v)

theorem of_certified [NeZero B.dim] {i : ℤ} (h : certified C B Y i) :
    (C.spot (unroll Y) 0).free := by
  apply free C B Y i
  intro v hv hn
  obtain ⟨m,hm⟩ := h v hv hn
  obtain ⟨t,ht,he⟩ := steps C B Y (i-m) m
  rw [sub_add_cancel] at he
  rw [he,smul_dotProduct,smul_eq_mul,← Matrix.dotProduct_mulVec]
  exact mul_ne_zero ht.ne' (hm.pair (fun j ↦ (pos C B Y _ j).le)
    (Finset.sum_pos (fun j _ ↦ pos C B Y _ j) Finset.univ_nonempty))

end Rear

end PMix.Lineage
