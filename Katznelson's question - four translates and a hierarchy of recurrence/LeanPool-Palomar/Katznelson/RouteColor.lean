module
public import Katznelson.RouteAddress

/-! The integer names, not just abstract local addresses. Limit.encoded can now be applied directly; all graph data come from the same schedule. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Palette Layout
variable {S : Set Profile} {P : Plan S} {A : Fleet}

open Filter
variable (P : Plan S) (F : Layout A) (h : Ready A)

/-- Lemma 11.1. The statements hold simultaneously at every cutoff,
with no uniform lower bound on the starting integer. -/
theorem color_lemma (n : ℕ) :
    let D := archive P h (F.deck.D A)
    let C := F.canvas P h n
    (∀ r ∈ D.records, r.last < n → ∀ a : ℤ,
      C.J a = C.J (a+r.d) → C.Z (a+r.d) - C.Z a = Reading.unit r.bit) ∧
    (∀ r s, D.Compatible r s → s.last < n → ∀ a : ℤ,
      C.color (a+((r.d-s.d).natAbs:ℤ)) ≠ C.color a) := by
  constructor
  · rintro _ ⟨r,rfl⟩ hr a
    exact fun hJ => Canvas.single _ _ (address F h r hr a) hJ.symm
  rintro _ _ ⟨⟨r,rfl⟩,⟨s,rfl⟩,e,_,ha⟩ hs a
  exact Canvas.proper _ _ ha (paired F h r s e ha hs) a

theorem encodes :
    Limit.Encodes (F.print P h) (archive P h (F.deck.D A)) := by
  constructor
  · rintro _ ⟨r,rfl⟩
    filter_upwards [eventually_gt_atTop r.l] with n hn
    exact address F h r hn
  rintro _ _ ⟨⟨r,rfl⟩,⟨s,rfl⟩,e,_,ha⟩
  filter_upwards [eventually_gt_atTop s.l] with n hn
  exact paired F h r s e ha hn

end Katznelson.Routing
end
