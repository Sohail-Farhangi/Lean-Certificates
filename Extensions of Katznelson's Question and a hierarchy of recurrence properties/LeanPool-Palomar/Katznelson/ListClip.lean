module
public import Katznelson.ListCommon

/-! A single permutation comparing the printed symbols and each prescribed initial segment of profile observations. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Routing.Layout
variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}

namespace Roof
variable (R : Roof t) (b : Digits) (d : ℤ)

abbrev Clip (t : ℕ) := Paint × (Fin t → Fin t → Bool)

def clip : Clip t :=
  (((stamps P A (deck A) R.n (R.mix b d),aux (R.part P b d A) (R.face P h b d)),
    tag (R.part P b d A) (R.face P h b d)),
    fun i => key t (choice (R.part P b d A) (R.face P h b d) i.val))

variable (s : Shift A t) (x : Hand t) (e : Extra) (Y : Roof t) (y : Hand t)

theorem clip_eq (eh : R.headline P h = Y.headline P h)
    (hm : ∀ a, label ((table t).machine (lower P h b s.1) (R.upper P h) x a) =
      label ((table t).machine (lower P h b s.1) (Y.upper P h) y a)) :
    R.clip P h b (R.index P h s x e) = Y.clip P h b (Y.index P h s y e) := by
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) (R.equal_code P h b s x e Y y eh)) ?_
  · exact (R.tag_eq P h b s x e).trans (Y.tag_eq P h b s y e).symm
  · change aux (R.part P b _ A) (R.face P h b _) = aux (Y.part P b _ A) (Y.face P h b _)
    funext a
    unfold aux
    rw [R.color_G P h b _ (R.seated P h s x e),R.color_C P h b _ (R.seated P h s x e),
      Y.color_G P h b _ (Y.seated P h s y e),Y.color_C P h b _ (Y.seated P h s y e)]
    exact Prod.ext (hm (a,false)) (hm (a,true))
  · exact funext (fun i => R.common P h b s x e Y y eh i.isLt.le)

theorem couple (eh : R.headline P h = Y.headline P h) :
    ∃ σ : Equiv.Perm (Hand t), ∀ s : Shift A t, ∀ e : Extra, ∀ b : Digits,
      Often (costAt t (table t).α) (fun x =>
        R.clip P h b (R.index P h s x e) = Y.clip P h b (Y.index P h s (σ x) e)) := by
  obtain ⟨σ,hσ⟩ := (table t).pair_all (R.upper P h) (Y.upper P h)
  exact ⟨σ,fun s e b => (hσ (lower P h b s.1)).mono
    (fun x hx => R.clip_eq P h b s x e Y _ eh hx)⟩

end Roof

end Katznelson.Refresh
end
