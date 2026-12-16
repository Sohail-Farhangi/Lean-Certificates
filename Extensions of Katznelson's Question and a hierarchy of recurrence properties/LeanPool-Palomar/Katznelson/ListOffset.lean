module
public import Katznelson.ListRoof

/-! Condition on a desired value of the entire incoming lower mask vector. It is obtained by translating one slot by an offset depending only on the roof. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Routing.Layout
variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}

namespace Roof
variable (R : Roof t) (b : Digits) (d : ℤ)

def shadow (i : Fin t) :=
  (current h R.z t).2 i + ∑ k ∈ Ico (t+1) R.n, (layout A).pour h R.z k i

def maskIn (b : Digits) (s : Prior A t) :=
  (layout A).masks h t b + spill t s

theorem mask_before {s : Prior A t}
    (hs : ((layout A).noise t d).earlier = s - R.shadow h) {i : ℕ} (hi : i < t) :
    (layout A).masks h R.n (R.mix b d) i = maskIn h b s i := by
  have hlo : ∑ k ∈ range t, (layout A).pour h (R.mix b d) k i =
      ∑ k ∈ range t, (layout A).pour h b k i := by
    apply sum_congr rfl
    intro k hk
    obtain ⟨_,a,c⟩ := R.low b d (mem_range.mp hk)
    rw [pour_eq h a c]
  have hup : ∑ k ∈ Ico (t+1) R.n, (layout A).pour h (R.mix b d) k i =
      ∑ k ∈ Ico (t+1) R.n, (layout A).pour h R.z k i := by
    apply sum_congr rfl
    intro k hk
    have ht : t < k := (mem_Ico.mp hk).1
    rw [pour_eq h (R.high b d ht.le).2 (R.beyond b d ht)]
  simp only [masks,Finset.sum_apply,maskIn,Pi.add_apply]
  rw [pieces _ R.above,hlo,hup]
  rw [pour,Pi.add_apply,pivot,hs]
  have ht : current h (R.mix b d) t = current h R.z t := by
    rw [current,current,(R.high b d le_rfl).2]
  simp only [ht,spill,dite_eq_left hi,Pi.sub_apply,shadow]
  abel

end Roof

end Katznelson.Refresh
end
