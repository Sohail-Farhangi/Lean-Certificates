module
public import Revision.AWPlay

/-! No nonempty collection of bounded-diameter clusters can survive every possible choice of pivot. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Weight Degree Clock
open scoped ComplexConjugate
namespace Walsh
variable {F G : Set Col} {p q a : Col} {d : ℕ}

abbrev Family := Set (Set Col)

def Survives (d : ℕ) (R : Family) :=
  R.Nonempty ∧ ∀ Q ∈ R, Q.Nonempty ∧ Q.Finite ∧ (∀ a ∈ Q, Normal a) ∧ Apart d Q ∧
    ∀ p ∈ Q, ∃ T ∈ R, Next Q p T

theorem no_cluster (d : ℕ) (R : Family) (hs : Survives d R) : False := by
  classical
  induction d generalizing R with
  | zero =>
    obtain ⟨Q,hQ⟩ := hs.1
    obtain ⟨⟨a,ha⟩,_,hn,hc,step⟩ := hs.2 Q hQ
    obtain ⟨G,hG,hg⟩ := step a ha
    obtain ⟨b,hb⟩ := (hs.2 _ hG).1
    obtain ⟨x,hx,he,_⟩ := hg _ hb
    exact he (equal (hn _ hx) (hn _ ha) (hc x hx a ha))
  | succ d ih =>
    let P (n : ℕ) := ∃ Q ∈ R, ∃ l : List Col, l.length = n ∧ Cover d Q l
    have ex : ∃ n, P n := by
      obtain ⟨Q,hQ⟩ := hs.1
      exact ⟨_,Q,hQ,_,rfl,self_cover d (hs.2 Q hQ).2.1⟩
    let n := Nat.find ex
    let T : Family := {H | ∃ Q ∈ R, ∃ (a : Col) (l : List Col), l.length+1 = n ∧
      Cover d Q (a::l) ∧ H = focus d Q a}
    apply ih T
    constructor
    · obtain ⟨Q,hQ,l,hl,hc⟩ := Nat.find_spec ex
      cases l with
      | nil =>
        obtain ⟨a,ha⟩ := (hs.2 _ hQ).1
        obtain ⟨b,hb,_⟩ := hc _ ha
        simp at hb
      | cons a l => exact ⟨_,Q,hQ,a,l,hl,hc,rfl⟩
    rintro _ ⟨Q,hQ,a,l,hl,hc,rfl⟩
    obtain ⟨_,hf,hn,hh,step⟩ := hs.2 Q hQ
    have hno : ¬ Cover d Q l := fun he =>
      (Nat.not_succ_le_self l.length) (hl.trans_le
        (Nat.find_min' ex ⟨_,hQ,l,rfl,he⟩))
    refine ⟨focus_hit hc hno,hf.subset (fun _ h => h.1),fun x hx => hn _ hx.1,
      fun _ hx _ hy => hx.2.trans hy.2.symm,?_⟩
    intro p hp
    obtain ⟨G,hG,hg⟩ := step _ hp.1
    exact ⟨focus d G (push a),
      ⟨G,hG,push a,l.map push,(by rw [List.length_map,hl]),hg.cover hh hp.1 hc,rfl⟩,
      hg.focused hh hp.1 a⟩

end Walsh

end Katznelson.Lifting.Averaging
end
