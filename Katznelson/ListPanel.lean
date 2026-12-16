module
public import Katznelson.ListVanish

/-! A panel consists of one rectangular array of low positions and all randomizing digits, with ordinary and higher digits fixed. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists Limit Filter Topology
open scoped Tower.Chain ENNReal

attribute [local instance] streamTop


structure Panel (A : Fleet) (t : ℕ) where
  n : ℕ
  hn : t < n
  a : ℤ
  k : Fin (spanAt A t)

variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}
namespace Panel
variable (U : Panel A t)

def roof := attic U.hn U.a U.k
def header := U.roof.headline P h
def lineAt (d j : ℤ) := move V (site U.a U.k d j) (display ((layout A).print P h) U.n)

theorem response_at {d j : ℤ} (hd : Valid A t d) (hj : Inside A t j) :
    key t (answer t (U.lineAt P h d j)) = U.header P h := by
  rw [lineAt,selected]
  let y := (deck A).digits A (site U.a U.k d j)
  change key t (choice ((layout A).cut P U.n y) ((layout A).view P h U.n y) t) = _
  unfold y
  rw [actual U.hn U.a U.k hd hj]
  exact congrArg (key t) (U.roof.response_high P h _ d le_rfl)

theorem printed (j d : ℤ) (hd : Valid A t d) (hj : Inside A t j) :
    (snapshot t (display ((layout A).print P h) U.n (site U.a U.k d j))).1 =
      U.roof.clip P h ((deck A).digits A j) d := by
  simp only [snapshot,display,Print.stream,Canvas.color,Canvas.J,Canvas.Z,Layout.print,
    Layout.canvas]
  rw [show (layout A).deck = deck A from rfl,actual U.hn U.a U.k hd hj]
  rfl


theorem low_values (j d : ℤ) (i : Fin t) :
    (snapshot t (display ((layout A).print P h) U.n (site U.a U.k d j))).2 i =
    (layout A).digits j i := by
  apply Fin.ext
  change (((deck A).digits A (site U.a U.k d j)).w i).toNat =
    (((deck A).digits A j).w i).toNat
  rw [(site_low U.a U.k d j i.isLt).1]

theorem shifted (d j z : ℤ) :
    U.lineAt P h d j z = display ((layout A).print P h) U.n (site U.a U.k d (z+j)) := by
  change display _ _ (z + site U.a U.k d j) = _
  rw [show z + site U.a U.k d j = site U.a U.k d (z+j) by unfold site; ring]

end Panel

end Katznelson.Refresh
end
