module

public import PCoeff.FabricCycles

/-! # Stacking the two end intervals in a height strip -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {a b i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}


variable (a b : Fin k) (z : Fin k → ℝ)

def stackHeight (i : Fin k) : ℝ :=
  if i = b then 0 else if i = a then z a + z b else z i

def unstackRaw (p : Fin k × ℝ) : Fin k × ℝ :=
  if p.1 = a ∧ z a ≤ p.2 then (b,p.2 - z a) else p

def stackRaw (p : Fin k × ℝ) : Fin k × ℝ :=
  if p.1 = b then (a,z a+p.2) else p

variable {a b z}
theorem unstack_mem {p : Fin k × ℝ} (hp : p.2 ∈ Ico 0 (stackHeight a b z p.1)) :
    (unstackRaw a b z p).2 ∈ Ico 0 (z (unstackRaw a b z p).1) := by
  rcases p with ⟨i,y⟩
  change y ∈ Ico 0 (stackHeight a b z i) at hp
  by_cases hi : i = b
  · simp [hi,stackHeight] at hp
  by_cases he : i = a
  · subst i
    rw [stackHeight,ite_eq_right hi,ite_eq_left rfl] at hp
    by_cases ht : z a ≤ y
    · simp only [unstackRaw,ht,and_self,↓reduceIte]
      exact ⟨sub_nonneg.mpr ht,by linarith [hp.2]⟩
    simpa [unstackRaw,ht] using (show y ∈ Ico 0 (z a) from ⟨hp.1,lt_of_not_ge ht⟩)
  simpa [unstackRaw,he,hi,stackHeight] using hp

theorem stack_mem (hn : a ≠ b) (hz : ∀ i, 0 < z i)
    {p : Fin k × ℝ} (hp : p.2 ∈ Ico 0 (z p.1)) :
    (stackRaw a b z p).2 ∈ Ico 0 (stackHeight a b z (stackRaw a b z p).1) := by
  rcases p with ⟨i,y⟩
  change y ∈ Ico 0 (z i) at hp
  by_cases hi : i = b
  · subst i
    simp only [stackRaw,stackHeight,hn,↓reduceIte]
    exact ⟨add_nonneg (hz a).le hp.1,add_lt_add_right hp.2 _⟩
  by_cases he : i = a
  · subst i
    simp only [stackRaw,stackHeight,hn,↓reduceIte]
    exact ⟨hp.1,hp.2.trans (lt_add_of_pos_right _ (hz _))⟩
  simpa [stackRaw,stackHeight,he,hi] using hp

end Fabric

end PMix.Fixed
