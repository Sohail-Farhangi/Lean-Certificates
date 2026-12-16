module
public import Katznelson.ListOrdinary

/-! All three digit coordinates are exactly those used in the comparison, with no limiting argument and no exceptional digits. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Limit
variable {A : Fleet} {t : ℕ}

def attic {n : ℕ} (hn : t < n) (a : ℤ) (k : Fin (spanAt A t)) : Roof t :=
  ⟨n,hn,(deck A).digits A (site a k 0 0)⟩

theorem inside_zero (A : Fleet) (t : ℕ) : Inside A t 0 :=
  ⟨le_rfl,by have := (deck A).pos A t; omega⟩

theorem valid_zero (A : Fleet) (t : ℕ) : Valid A t 0 :=
  ⟨le_rfl,by have := (deck A).positive t; omega⟩

theorem actual {n : ℕ} (hn : t < n) (a : ℤ) (k : Fin (spanAt A t))
    {d j : ℤ} (hd : Valid A t d) (hj : Inside A t j) :
    (deck A).digits A (site a k d j) = (attic hn a k).mix ((deck A).digits A j) d := by
  have he := (last_q a k hj hd).trans
    (last_q a k (inside_zero A t) (valid_zero A t)).symm
  have hu := fun i (hi : t < i) => (deck A).upper A he (show t+1 ≤ i from hi)
  have hv := ordinary a k d hj
  apply Digits.mk.injEq _ _ _ _ _ _ |>.mpr
  refine ⟨?_,?_,?_⟩
  · funext i
    rcases lt_trichotomy i t with hl|rfl|hh
    · exact (site_low a k d j hl).1.trans ((attic hn a k).low ((deck A).digits A j) d hl).1.symm
    · exact hv.1.trans ((attic hn a k).high ((deck A).digits A j) d le_rfl).1.symm
    exact (hu i hh).1.trans ((attic hn a k).high ((deck A).digits A j) d hh.le).1.symm
  · funext i
    rcases lt_trichotomy i t with hl|rfl|hh
    · exact (site_low a k d j hl).2.1.trans ((attic hn a k).low ((deck A).digits A j) d hl).2.1.symm
    · exact hv.2.trans ((attic hn a k).high ((deck A).digits A j) d le_rfl).2.symm
    exact (hu i hh).2.1.trans ((attic hn a k).high ((deck A).digits A j) d hh.le).2.symm
  · funext i
    rcases lt_trichotomy i t with hl|rfl|hh
    · exact (site_low a k d j hl).2.2.trans ((attic hn a k).low ((deck A).digits A j) d hl).2.2.symm
    · exact (read_d a k hj hd).trans ((attic hn a k).pivot ((deck A).digits A j) d).symm
    exact (hu i hh).2.2.trans ((attic hn a k).beyond ((deck A).digits A j) d hh).symm

end Katznelson.Refresh
end
