module
public import Revision.XQTargetsMove
public import Revision.XQAdvance

/-! An induction call at the reduced system both forms the new hit and moves all earlier hits forward. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial
variable {F P : Finset Pol} {b : Pol} {d : ℕ}

variable {X : Type} [MetricSpace X] {T : System X} {V : Pol → Set X} {W : Set X} {x : X}

def FreeShifts (F : Finset Pol) (D : Finset ℤ) :=
  ∀ a ∈ D, ∀ p ∈ F, 1 < p.natDegree → ∀ q ∈ F, bend p a ≠ q

theorem advance {e : ℕ} (h : Proper F) (hb : b ∈ F)
    (he : e = 0 ∨ e ≤ d ∧ b.natDegree ≤ d)
    (hr : Ready T F d V W x) (hl : ∀ p ∈ F, p.natDegree ≤ 1 → V p = V 0)
    (D : Finset ℤ) (hd : FreeShifts F D)
    (ih : Rich T (chop F (insert 0 D) b) e)
    (P : Finset Pol) (l : ℤ) : Advancement T F P D V W l := by
  have hb0 := h.1 _ hb
  obtain ⟨u,hu⟩ := move_ready hr hb (chopped _ hb0) he (E:=chop F (insert 0 D) b)
  obtain ⟨n,hn,y,⟨hv,hw⟩,hf,hp'⟩ := ih _ _ _ hu _ (chopped (F:=insert 0 P) (insert 0 D) hb0).1 l
  have hw' (q) (hq : q ∈ insert 0 P) (a) (ha : a ∈ insert 0 D) :
      T ((bend q a).eval n) (T (-(b.eval n)) y) ∈ W :=
    release_chop (V:=fun _ => W) hw hp' hq ha
  have hz := hw' 0 (by simp) 0 (by simp)
  rw [bend_start (p:=0) (by simp),eval_zero,T.zero] at hz
  refine ⟨n,hn,_,hz,?_,?_,fun a ha q hq => hw' _ (Finset.mem_insert_of_mem hq) _ ha⟩
  · intro p ht
    have he' := release_chop hv hf ht (show (0:ℤ) ∈ insert 0 D by simp)
    rwa [bend_start (h.1 _ ht),move_start ht] at he'
  intro a ha p ht
  have hy := release_chop hv hf ht (Finset.mem_insert_of_mem ha)
  rwa [move_previous (hd _ ha) hl ht] at hy


end Katznelson.Progression
end
