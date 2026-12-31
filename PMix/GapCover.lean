module

public import PMix.Gaps

/-! # Full measure of the disjoint marked cylinders -/
@[expose] public section
noncomputable section
open Matrix Set PMix.SectionMap MeasureTheory
open scoped Matrix
namespace PMix.Rauzy

variable {k : ℕ} {N : ℕ} {r : Rows (Fin k)} {x : Fin k → ℝ}
  {A B v w : List (Arrow (Fin k))}

theorem firstGap_exists (hA : Walk r A r) (hB : Walk r B r)
    (hv : Walk r v r) (hx : x ∈ raw (marked A B v)) :
    ∃ i : Gaps r A B, x ∈ raw (marked A B i.val) := by
  classical
  let P := fun n ↦ ∃ w, Walk r w r ∧ x ∈ raw (marked A B w) ∧ w.length = n
  have hn : ∃ n, P n := ⟨_,v,hv,hx,rfl⟩
  obtain ⟨w,hw,hy,he⟩ := Nat.find_spec hn
  suffices h : FirstGap r A B w from ⟨⟨w,h⟩,hy⟩
  refine ⟨hw,?_⟩
  intro u hu t ht
  have ht' := marked_walk hA hB hw
  rw [ht] at ht' hy
  have ht'' := (marked_walk hA hB hu).after ht'
  rw [he]
  exact Nat.find_min' hn ⟨u,hu,ht''.raw_prefix hy,rfl⟩

theorem gap_after_seen (hA : Walk r A r) (hB : Walk r B r)
    (hx : x ∈ raw B) (hy : x ∈ seen r (B ++ A ++ B) r) :
    ∃ i : Gaps r A B, x ∈ raw (marked A B i.val) := by
  obtain ⟨v,hv,hy⟩ := mem_seen.mp hy
  rw [← List.append_assoc,← List.append_assoc] at hy
  have hz := hA.raw_prefix (hB.raw_prefix hy)
  obtain ⟨w,hw,hg⟩ := hB.raw_rest (hv.append hB) hx hz
    (by rw [List.length_append]; omega)
  rw [hw] at hy
  exact firstGap_exists hA hB hg hy

def slice (l : List (Arrow (Fin k))) : Set (Fin k → ℝ) := raw l ∩ simplex k

theorem Walk.raw_pos (h : Walk r B r) (hx : x ∈ raw B) : ∀ i, 0 < x i :=
  (h.mem_raw.mp hx).choose_spec.positive

theorem Arena.slice_cover [NeZero k] (H : Arena r N) (hA : Walk r A r) (hB : Walk r B r) :
    slice B ≤ᵐ[coneNormal (slice B)] ⋃ i : Gaps r A B, slice (marked A B i.val) := by
  refine H.normal_cover ((hB.append hA).append hB)
    (fun z hz ↦ (raw_nil z).mpr (hB.raw_pos hz.1)) ?_
  rintro z ⟨⟨hz,hs⟩,hv⟩
  obtain ⟨i,hi⟩ := gap_after_seen hA hB hz hv
  exact mem_iUnion.mpr ⟨i,hi,hs⟩

end PMix.Rauzy
