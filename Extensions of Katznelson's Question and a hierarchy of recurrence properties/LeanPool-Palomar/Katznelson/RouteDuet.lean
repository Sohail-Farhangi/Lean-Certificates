module
public import Katznelson.RouteCompare

/-! The exact comparison for the signed difference of two compatible records. The endpoints have opposite bits. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Palette Layout
variable {S : Set Profile} {P : Plan S} {A : Fleet}

variable (F : Layout A) (h : Ready A) (D : ℕ → ℕ) {n : ℕ} {a b : Digits}

theorem duet (r s : Hop P A) (e : r.l < s.i) (ha : r.a ≠ s.a) (hs : s.l < n)
    (hx : ∀ t < n, b.x t = a.x t +
      ((if t = r.l then r.high h else 0) - (if t = s.l then s.high h else 0)))
    (hd : ∀ t < n, b.d t = a.d t) :
    ∃ u, Comparison (F.cut P n a) {r.record h D,s.record h D}
      (F.view P h n a) u (F.view P h n b) := by
  have hl := e.trans s.before
  have hr := hl.trans hs
  have he := r.release_two h s F hl hs hx hd
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := two_bends e ha he (tops h b)
  apply compare P F h D
  · intro v hv
    rcases Set.mem_insert_iff.mp hv with rfl|hv
    · exact ⟨r,rfl,hr,.inl (r.horizontal h (by simpa [hl.ne] using hx _ hr)),i,1,hi⟩
    obtain rfl := Set.mem_singleton_iff.mp hv
    have hb : a.x s.l = b.x s.l + s.high h := by
      rw [hx s.l hs,ite_eq_right hl.ne',ite_eq_left rfl,zero_sub]
      abel
    exact ⟨s,rfl,hs,.inr (s.horizontal h hb),j,-1,hj⟩
  · intro v hv w hw
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv hw
    rcases hv with rfl|rfl <;> rcases hw with rfl|rfl
    · exact fun _ => rfl
    · exact fun h => (ha h.symm).elim
    · exact fun h => (ha h).elim
    exact fun _ => rfl
  · intro t ht hp
    have hn : t ≠ r.l := (hp (r.record h D) (by simp)).symm
    have hm : t ≠ s.l := (hp (s.record h D) (by simp)).symm
    unfold tops current
    rw [hx _ ht,ite_eq_right hn,ite_eq_right hm,sub_zero,add_zero]
  intro t _ hp
  have hn : ¬r.active t :=
    fun hu => hp (r.record h D) (by simp) ((enabled_iff P r.lt.le).mp hu)
  have hm : ¬s.active t :=
    fun hu => hp (s.record h D) (by simp) ((enabled_iff P s.lt.le).mp hu)
  exact sub_eq_zero.mp ((congrFun he t).trans (by
    rw [Pi.sub_apply,r.out hn,s.out hm,sub_zero]))

end Katznelson.Routing
end
