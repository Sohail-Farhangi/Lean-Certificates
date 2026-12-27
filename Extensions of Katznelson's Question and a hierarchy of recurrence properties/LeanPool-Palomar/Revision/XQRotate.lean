module
public import Revision.XQZoom

/-! Preservation of all old successes, including auxiliary constraints, under expansion of the list. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial

variable {X : Type} [MetricSpace X] {T : System X} {V : Pol → Set X} {W Z : Set X}
    {F P : Finset Pol} {d : ℕ} {x y : X} {L : Finset ℤ} {B : Logbook} {l i n : ℤ}

theorem times_interchange (a b : ℤ) (z : X) : T a (T b z) = T b (T a z) := by
  rw [←T.add,add_comm,T.add]

theorem times_bend (p : Pol) (a n : ℤ) (z : X) :
    T (p.eval a) (T ((bend p a).eval n) z) = T (p.eval (a+n)) z := by
  rw [← T.add,bend_eval,add_sub_cancel]

theorem add_archive (h : ∀ p ∈ F, T (p.eval n) y ∈ zoom T V (archive T F B V) i p)
    (h' : ∀ a ∈ B.image Prod.snd, ∀ p ∈ F,
      T ((bend p a).eval n) y ∈ zoom T V (archive T F B V) i 0) :
    y ∈ archive T F (growLog B i n) V := by
  intro a ha p hp
  rcases Finset.mem_insert.mp ha with rfl|ha
  · rw [times_interchange]
    exact (h p hp).1
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
  have he := (h' _ (Finset.mem_image_of_mem _ hb) p hp).2 rfl b hb p hp
  rw [times_interchange b.1,times_bend] at he
  exact he

theorem add_band (hc : Center P) (hy : y ∈ band T P B Z)
    (h : ∀ a ∈ insert 0 (B.image Prod.snd), ∀ q ∈ P, T ((bend q a).eval n) y ∈ band T P B Z) :
    y ∈ band T P (growLog B i n) Z := by
  refine ⟨hy.1,?_⟩
  intro a ha q hq
  rcases Finset.mem_insert.mp ha with rfl|ha
  · have he := (h 0 (by simp) q hq).1
    rw [bend_start (hc q hq)] at he
    exact he
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
  have he := (h _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb)) q hq).2 b hb q hq
  rw [times_bend] at he
  exact he


end Katznelson.Progression
end
