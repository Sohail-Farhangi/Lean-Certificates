module
public import Katznelson.ListBias

/-! After translating, the complete carry vector is a common lower contribution plus the prescribed uniform slot. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Routing.Layout
variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}

namespace Roof
variable (R : Roof t) (b : Digits) (d : ℤ)

theorem ink_below {i : ℕ} (hi : i < t) :
    ink P A (deck A) (R.mix b d) i = ink P A (deck A) b i := by
  obtain ⟨hw,hx,hd⟩ := R.low b d hi
  rw [ink,ink,hw,hx,hd]

theorem ink_above {i : ℕ} (hi : t < i) :
    ink P A (deck A) (R.mix b d) i = ink P A (deck A) R.z i := by
  obtain ⟨hw,hx⟩ := R.high b d hi.le
  rw [ink,ink,hw,hx,R.beyond b d hi]

variable (s : Shift A t) (x : Hand t) (e : Extra)

theorem tag_eq :
    stamps P A (deck A) R.n (R.mix b (R.index P h s x e)) =
    stamps P A (deck A) t b + s.2.2 := by
  let j := R.index P h s x e
  have hl : ∑ i ∈ range t, ink P A (deck A) (R.mix b j) i = stamps P A (deck A) t b :=
    sum_congr rfl fun _ hi => R.ink_below P b j (mem_range.mp hi)
  have hu : ∑ i ∈ Ico (t+1) R.n, ink P A (deck A) (R.mix b j) i =
      ∑ i ∈ Ico (t+1) R.n, ink P A (deck A) R.z i :=
    sum_congr rfl fun _ hi => R.ink_above P b j (mem_Ico.mp hi).1
  obtain ⟨hw,hx⟩ := R.high b j le_rfl
  rw [stamps,pieces _ R.above,hl,hu,ink,hw,hx,R.mark_at P h b s x e,tagOffset]
  abel

end Roof

end Katznelson.Refresh
end
