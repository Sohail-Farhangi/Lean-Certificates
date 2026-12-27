module
public import Revision.XQGrow

/-! Polynomial focusing: can force arbitrary nonlinear targets if the reduced tests are available. Every old request survives. -/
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
theorem focus (hm : T.Minimal) (h : Proper F) (hb : b ∈ F)
    (he : e = 0 ∨ e ≤ d ∧ b.natDegree ≤ d)
    (hlin : ∀ p ∈ F, p.natDegree ≤ 1 → p.natDegree ≤ d)
    (ih : ∀ D, Rich T (chop F D b) e) :
    Rich T F d := by
  intro V W x hr P hp l
  obtain ⟨L,Z,hc,hx⟩ := canopy hm hr
  obtain ⟨m,hs⟩ := beyond F
  let k := max m l
  have hl (p) (ht : p ∈ F) (h' : p.natDegree ≤ 1) := hr.low _ ht (hlin _ ht h')
  suffices hw : Win T F P V W k by
    obtain ⟨n,hn,hw'⟩ := hw
    exact ⟨_,(le_max_right m l).trans hn,hw'⟩
  by_contra hn
  have hg (s : ℕ) : ∃ B y, saved T F P V L Z k B y ∧ (B.image Prod.fst).card = s := by
    induction s with
    | zero =>
      refine ⟨∅,x,?_,by simp⟩
      simp [saved,archive,band,hx]
    | succ s ih' =>
      obtain ⟨B,y,hy,h'⟩ := ih'
      obtain ⟨i,hi,ht⟩ := hc.cover y hy.2.2.1
      have ha : i ∉ B.image Prod.fst := fun e => hn (success hc hy e ht)
      obtain ⟨z,n,hz⟩ := improve h hb he hr hl ih hc hp
        (fun a hle => hs _ ((le_max_left m l).trans hle)) hy hi ht
      exact ⟨_,_,hz,(count_grow ha).trans (congrArg Nat.succ h')⟩
  obtain ⟨B,y,hy,h'⟩ := hg (L.card + 1)
  have hsub : B.image Prod.fst ⊆ L := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    exact (hy.1 _ ha).1
  have := Finset.card_le_card hsub
  omega


end Katznelson.Progression
end
