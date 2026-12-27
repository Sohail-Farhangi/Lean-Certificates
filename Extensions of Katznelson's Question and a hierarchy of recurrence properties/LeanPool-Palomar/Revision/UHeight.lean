module
public import Revision.UBind

/-! Finite compact towers, the point case, and the simultaneous reduction to admissible integer generalized polynomials. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness



def Height : ℕ → Process → Prop
  | 0,Y => Subsingleton Y.Y
  | n+1,Y => ∃ Z, Height n Z ∧ Z.Ergodic ∧ CompactStep Z Y

def RankAtMost (n : ℕ) (Y : Process) := ∃ m ≤ n, Height m Y

variable {G : Type} [Group G] [TopologicalSpace G] {T J : G} {Z : Process}

theorem point_good (hz : Subsingleton Z.Y) (h : Place T J) : Good T Z J := by
  intro U hu W hw l A ha F hf _
  obtain ⟨t,ht,hw',hu'⟩ := PlaceTime h hu hw l
  refine ⟨t,ht,hw',hu',Z.pos_mono ha (Z.measure_part ha hf _) ?_⟩
  intro z h
  exact Z.mem.mpr ⟨h,fun f _ => (hz.elim z (Z.R (f t) z)) ▸ h⟩

def AdmissibleReturns (R : Set ℕ) (Z : Process) :=
  ∀ (A : Set Z.Y), Z.Pos A → ∀ (k : ℕ) (q : Fin k → Time), (∀ i, Admissible (q i)) →
    ∀ L : ℕ, ∃ t ∈ R, L < t ∧ Z.Pos (Z.Part A (Set.range q) t)

def Captures (R : Set ℕ) (T J : G) :=
  ∃ U ∈ 𝓝 J, ∀ n : ℕ, 0 < n → T^n ∈ U → n ∈ R

theorem admissible_of_good {R : Set ℕ} (hr : Captures R T J)
    (h : Good T Z J) : AdmissibleReturns R Z := by
  intro A ha k q hq L
  obtain ⟨U,hu,he⟩ := hr
  obtain ⟨F,hf,hs,hw⟩ := finite_candidates q hq

  obtain ⟨t,ht,hq',ht',hp⟩ := h U hu _ (show {n | ∀ i, ∃ p ∈ F, p n = q i n} ∈ around from hw)
    (L:ℤ) A ha F hf hs
  have he' : (t.toNat : ℤ) = t := by omega
  refine ⟨t.toNat,he _ (by omega) ?_,by omega,?_⟩
  · rw [← zpow_natCast,he']; exact ht'
  rw [he']
  apply Z.pos_mono hp (Z.measure_part ha (Set.finite_range q) _)
  intro z hz
  obtain ⟨ha',hr'⟩ := Z.mem.mp hz
  refine Z.mem.mpr ⟨ha',?_⟩
  rintro _ ⟨i,rfl⟩
  obtain ⟨p,hp',he''⟩ := hq' i
  rw [← he'']; exact hr' p hp'

end Katznelson.Lifting
end
