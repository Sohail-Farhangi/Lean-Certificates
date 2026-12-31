module

public import PMix.SeamLengths

/-! # Stacking the first and last columns in either order -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]



namespace Board
variable (B : Board e n)

def endLabel (n : ℕ) (b : Bool) : Fin (n+1) := if b then Fin.last n else 0

def splitRaw (b : Bool) (p : Fin n × ℝ) : Fin (n+1) × ℝ :=
  if p.1 = 0 then
    if p.2 < B.r (endLabel n b) then (endLabel n b,p.2)
    else (endLabel n (!b),p.2 - B.r (endLabel n b))
  else (p.1.castSucc,p.2)

theorem extent_zero (b : Bool) :
    B.extent 0 = B.r (endLabel n b) + B.r (endLabel n (!b)) := by
  cases b <;> simp [extent,endLabel,add_comm]

theorem split_mem (b : Bool) {p : Fin n × ℝ} (hp : p.2 ∈ Ico 0 (B.extent p.1)) :
    (B.splitRaw b p).2 ∈ Ico 0 (B.r (B.splitRaw b p).1) := by
  rcases p with ⟨i,y⟩
  change y ∈ Ico 0 (B.extent i) at hp
  by_cases hi : i = 0
  · subst i
    rw [B.extent_zero b] at hp
    simp only [splitRaw,ite_true]
    split
    · exact ⟨hp.1,by assumption⟩
    exact ⟨sub_nonneg.mpr (by linarith),by dsimp; linarith [hp.2]⟩
  simp only [splitRaw,ite_eq_right hi]
  simpa only [extent,ite_eq_right hi,add_zero] using hp

def splitEdge (b : Bool) (p : Strip B.extent) : Strip B.r :=
  ⟨B.splitRaw b p.val,B.split_mem b p.property⟩

def mergeRaw (b : Bool) (p : Fin (n+1) × ℝ) : Fin n × ℝ :=
  if p.1 = endLabel n b then (0,p.2) else
    if p.1 = endLabel n (!b) then (0,p.2 + B.r (endLabel n b))
    else (Nat.cast p.1.val,p.2)

theorem ends_ne (b : Bool) : endLabel n b ≠ endLabel n (!b) := by
  have h : (0 : Fin (n+1)) ≠ Fin.last n := fun he ↦
    (NeZero.ne n) (by simpa using congrArg Fin.val he.symm)
  cases b <;> simp [endLabel,h,h.symm]

theorem middle {i : Fin n} (hi : i ≠ 0) (b : Bool) :
    i.castSucc ≠ endLabel n b := by
  cases b
  · exact fun he ↦ hi (Fin.castSucc_injective _ he)
  exact (Fin.castSucc_lt_last _).ne

end Board
end PMix.Sectors
