module
public import Revision.ZAPNext

/-! Finite descent: repeatedly erase any pivot and replace remaining labels by allowed descendants. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Polynomial Degree
namespace Branch
variable {i d : ℕ} {Q W : Set Poly} {p q a : Poly}
abbrev Family := Set (Set Poly)
def Survives (i d : ℕ) (B : Family) :=
  B.Nonempty ∧ ∀ Q ∈ B, Q.Nonempty ∧ Q.Finite ∧ Distinct i Q ∧ Apart d Q ∧
    ∀ p ∈ Q, ∃ T ∈ B, Next Q p T

theorem stop (i k : ℕ) (B : Family) (hs : Survives i (i+k) B) : False := by
  classical
  induction k generalizing B with
  | zero =>
    obtain ⟨Q,hQ⟩ := hs.1
    obtain ⟨⟨a,ha⟩,_,hn,hc,step⟩ := hs.2 Q hQ
    obtain ⟨G,hG,hg⟩ := step a ha
    obtain ⟨b,hb⟩ := (hs.2 _ hG).1
    obtain ⟨x,hx,he,_⟩ := hg _ hb
    exact he (hn x hx a ha (hc x hx a ha))
  | succ k ih =>
    let d := i+k
    let P (n : ℕ) := ∃ Q ∈ B, ∃ l : List Poly, l.length = n ∧ Cover d Q l
    have ex : ∃ n, P n := by
      obtain ⟨Q,hQ⟩ := hs.1
      exact ⟨_,Q,hQ,_,rfl,self_cover d (hs.2 Q hQ).2.1⟩
    let n := Nat.find ex
    let T : Family := {H | ∃ Q ∈ B, ∃ (a : Poly) (l : List Poly), l.length+1 = n ∧
      Cover d Q (a::l) ∧ H = region d Q a}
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
      (Nat.not_succ_le_self l.length) (hl.trans_le (Nat.find_min' ex ⟨_,hQ,l,rfl,he⟩))
    refine ⟨hit hc hno,hf.subset (fun _ h => h.1),fun x hx y hy => hn x hx.1 y hy.1,
      fun _ hx _ hy => hx.2.trans hy.2.symm,?_⟩
    intro p hp
    obtain ⟨G,hG,hg⟩ := step _ hp.1
    exact ⟨region d G a,⟨G,hG,a,l,hl,hg.cover hh hp.1 hc,rfl⟩,hg.focused hh hp.1 a⟩
end Branch

end Katznelson.Lifting.Averaging.ZeroMean
end
