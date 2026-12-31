module

public import PCoeff.Site

/-! # The shortest block reaching a prescribed split length -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure
open scoped Classical
variable {ι α : Type} {G : Gauge α} {p : ℝ}

namespace Site
variable {D : ι → Site α} {e : ι → ℝ} {x : Choices D} {l : List ι}


theorem first_crossing {B : ℝ} (hB : ∀ i, ((D i).len:ℝ) ≤ B) (h₀ : 0 ≤ B)
    {t : ℝ} (ht : 0 ≤ t) (hl : t ≤ depth D l) :
    ∃ a b : List ι, l = a ++ b ∧ t ≤ depth D a ∧ (depth D a:ℝ) ≤ t+B := by
  induction l generalizing t with
  | nil =>
    refine ⟨[],[],rfl,hl,?_⟩
    simpa only [depth,Nat.cast_zero] using add_nonneg ht h₀
  | cons i l ih =>
    rcases le_total t ((D i).len:ℝ) with he|he
    · refine ⟨[i],l,rfl,?_ ,?_⟩
      · simpa [depth] using he
      simpa [depth] using (hB i).trans (le_add_of_nonneg_left ht)
    rw [depth,Nat.cast_add] at hl
    obtain ⟨a,b,h,h₁,h₂⟩ := ih (sub_nonneg.mpr he) (by linarith)
    refine ⟨i::a,b,by rw [h,List.cons_append],?_,?_⟩ <;>
      rw [depth,Nat.cast_add] <;> linarith

theorem depth_reverse (D : ι → Site α) (l : List ι) :
    depth D l.reverse = depth D l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [depth_add,depth,ih,add_comm]

theorem last_crossing {B : ℝ} (hB : ∀ i, ((D i).len:ℝ) ≤ B) (h₀ : 0 ≤ B)
    {t : ℝ} (ht : 0 ≤ t) (hl : t ≤ depth D l) :
    ∃ a b : List ι, l = b ++ a ∧ t ≤ depth D a ∧ (depth D a:ℝ) ≤ t+B := by
  obtain ⟨a,b,h,ha,hb⟩ := first_crossing (l := l.reverse) hB h₀ ht
    (by rwa [depth_reverse])
  refine ⟨a.reverse,b.reverse,?_,by rwa [depth_reverse],by rwa [depth_reverse]⟩
  simpa using congrArg List.reverse h

end Site

end Radial

end PMix.Fixed
