module
public import Katznelson.CoverTest
public import Katznelson.Boxes
public import Katznelson.Intervals

/-! Complement formulation of the two questions following Proposition 2.1. -/
@[expose] public section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


def outside (D : Set ℤ) := {n : ℕ | 0 < n ∧ (n : ℤ) ∉ D}

theorem complement_test (D : Set ℤ) (hz : 0 ∈ D) (hs : ∀ t ∈ D, -t ∈ D) :
    Bohr (outside D) ↔ ¬ ∃ B : Box, B.region ⊆ D := by
  constructor
  · rintro h ⟨B,hsu⟩
    obtain ⟨n,hn,_,hp⟩ := h B.d B.pos B.ε B.rad B.α
    exact hn.2 (hsu (by intro j; simpa using hp j))
  intro h d hd ε he α
  let B : Box := ⟨d,hd,α,ε,he⟩
  obtain ⟨t,ht,hn⟩ := not_subset.mp (show ¬ B.region ⊆ D from fun hh => h ⟨B,hh⟩)
  have ne : t ≠ 0 := by rintro rfl; contradiction
  rcases lt_or_gt_of_ne ne with hneg|hpos
  · have e : ((-t).toNat : ℤ) = -t := Int.toNat_of_nonneg (by omega)
    have hp : 0 < (-t).toNat := by omega
    refine ⟨(-t).toNat,⟨hp,?_⟩,hp,fun i => ?_⟩
    · intro hi
      apply hn
      simpa only [e,neg_neg] using hs _ hi
    · have hh := ht i
      change ‖t • α i‖ < ε at hh
      simpa only [natCast_zsmul] using
        (show ‖((-t).toNat : ℤ) • α i‖ < ε by rw [e,neg_smul,norm_neg]; exact hh)
  have e := Int.toNat_of_nonneg hpos.le
  have hp : 0 < t.toNat := by omega
  refine ⟨t.toNat,⟨hp,by rwa [e]⟩,hp,fun i => ?_⟩
  simpa only [natCast_zsmul] using (show ‖(t.toNat : ℤ) • α i‖ < ε by rw [e]; exact ht i)

theorem meet_box (R : Set ℕ) (h : Bohr R) {D : Set ℤ}
    (hb : ∃ B : Box, B.region ⊆ D) :
    ∃ n ∈ R, 0 < n ∧ (n : ℤ) ∈ D := by
  obtain ⟨B,hs⟩ := hb
  obtain ⟨n,hn,hp,ht⟩ := h B.d B.pos B.ε B.rad B.α
  exact ⟨n,hn,hp,hs (by intro j; simpa using ht j)⟩


theorem difference_question :
    (∀ R : Set ℕ, Bohr R ↔ TopRec R) ↔
      ∀ A : Set ℤ, Syndetic A → ∃ B : Box, B.region ⊆ Diff A := by
  constructor
  · intro h A hs
    by_contra hd
    have hz : 0 ∈ Diff A := by
      obtain ⟨F,hF⟩ := hs
      obtain ⟨i,_,hi⟩ := hF 0
      exact ⟨0+i,hi,by rwa [add_zero]⟩
    have hn : ∀ n ∈ Diff A, -n ∈ Diff A := by
      rintro n ⟨a,ha,hb⟩
      exact ⟨a+n,hb,by simpa using ha⟩
    have hb := (complement_test (Diff A) hz hn).mpr hd
    exact ChromaticRec.diff (TopRec.chromatic ((h _).mp hb)) A hs fun _ h₁ _ a ha hb => h₁.2 ⟨a,ha,hb⟩
  intro h R
  refine ⟨fun hR => DiffRec.top ?_,top_bohr⟩
  intro A hs hi
  obtain ⟨n,hn,hp,a,ha,hb⟩ := meet_box R hR (h A hs)
  exact hi n hn hp a ha hb

def monoDiff {q : ℕ} (c : ℤ → Fin q) := {n : ℤ | ∃ a, c (a+n) = c a}

theorem coloring_question :
    (∀ R : Set ℕ, Bohr R ↔ TopRec R) ↔
      ∀ q : ℕ, ∀ c : ℤ → Fin q, ∃ B : Box, B.region ⊆ monoDiff c := by
  constructor
  · intro h q c
    by_contra hd
    have hz : 0 ∈ monoDiff c := ⟨0,by simp⟩
    have hn : ∀ n ∈ monoDiff c, -n ∈ monoDiff c := by
      rintro n ⟨a,ha⟩
      exact ⟨a+n,by simpa using ha.symm⟩
    have hb := (complement_test (monoDiff c) hz hn).mpr hd
    exact TopRec.chromatic ((h _).mp hb) q ⟨c,fun _ h₁ _ a ha => h₁.2 ⟨a,ha⟩⟩
  intro h R
  refine ⟨fun hR => DiffRec.top (ChromaticRec.diff ?_),top_bohr⟩
  rintro q ⟨c,hc⟩
  obtain ⟨n,hn,hp,a,ha⟩ := meet_box R hR (h q c)
  exact hc n hn hp a ha

end Katznelson.Paper
end
