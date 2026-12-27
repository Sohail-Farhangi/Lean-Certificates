module
public import Revision.XQRotate
public import Revision.XQRepeat

/-! A single growth step at a translate of the base target. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial

variable {X : Type} [MetricSpace X] {T : System X} {V : Pol → Set X} {W Z : Set X}
    {F P : Finset Pol} {d : ℕ} {x y : X} {L : Finset ℤ} {B : Logbook} {l i n : ℤ}

variable [CompactSpace X] [Fact (Distal T)] {b : Pol} {e : ℕ}
theorem improve (h : Proper F) (hb : b ∈ F)
    (he : e = 0 ∨ e ≤ d ∧ b.natDegree ≤ d)
    (hr : Ready T F d V W x) (hl : ∀ p ∈ F, p.natDegree ≤ 1 → V p = V 0)
    (ih : ∀ D, Rich T (chop F D b) e)
    (hc : Canopy T F V W L Z) (hp : Center P)
    (hs : ∀ a ≥ l, ∀ p ∈ F, 1 < p.natDegree → ∀ q ∈ F, bend p a ≠ q)
    (hy : saved T F P V L Z l B y) (hi : i ∈ L) (ht : T i y ∈ V 0) :
    ∃ z, ∃ n, saved T F P V L Z l (growLog B i n) z := by
  have hm := zoom_ready hr hc hy hi ht
  have hd : FreeShifts F (B.image Prod.snd) := by
    intro a ha
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp ha
    exact hs _ (hy.1 w hw).2
  obtain ⟨n,hn,z,hz,h1,h2,h3⟩ := advance h hb he hm
    (fun p ht h' => zoom_eq (hl p ht h')) _ hd (ih _) P (max l 0)
  exact ⟨z,n,keep_times hy hi ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn),
    add_archive h1 h2,add_band hp hz h3⟩


end Katznelson.Progression
end
