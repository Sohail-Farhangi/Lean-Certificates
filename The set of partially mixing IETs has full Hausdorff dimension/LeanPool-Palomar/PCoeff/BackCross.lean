module

public import PCoeff.BackSafe

/-! # Comparing the sweeps of both ends -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


namespace Tide
open Prism

open Harbor Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}

namespace Back


theorem cross (hp : p.Valid) (hx : ∀ i, 0 < x i) (hd : 0 ≤ d)
    (ha : a+d ∈ base x) (h : (p.iet x)^[m] a ∈ ends p x d) :
    ∃ j ≤ m, (p.iet x)^[j] (a+d) ∈ near p x d := by
  induction m generalizing a with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    exact Classical.byContradiction fun h' ↦ (safe hp hx hd ha h').1 h
  | succ m ih =>
    by_cases ht : a+d ∈ near p x d
    · exact ⟨0,Nat.zero_le _,ht⟩
    have he := (safe hp hx hd ha ht).2
    have hb := hp.iet_mapsTo hx ha
    rw [he] at hb
    rw [Function.iterate_succ_apply] at h
    obtain ⟨j,hj,hh⟩ := ih hb h
    exact ⟨j+1,Nat.succ_le_succ hj,by rwa [Function.iterate_succ_apply,he]⟩

theorem compare (hp : p.Valid) (hx : ∀ i, 0 < x i) (hd : 0 ≤ d) (n : ℕ) :
    sweep (p.iet x) (base x) (ends p x d) n ⊆
      Ico ((∑ i, x i)-d) (∑ i, x i) ∪
      (fun a ↦ a+d) ⁻¹' sweep (p.iet x) (base x) (near p x d) n := by
  intro a ha
  obtain ⟨m,hm,hb,hc⟩ := mem_iUnion₂.mp ha
  by_cases hh : (∑ i, x i)-d ≤ a
  · exact Or.inl ⟨hh,hc.2⟩
  have ht : a+d ∈ base x := ⟨add_nonneg hc.1 hd,lt_sub_iff_add_lt.mp (not_le.mp hh)⟩
  obtain ⟨j,hj,he⟩ := cross hp hx hd ht (m:=m) hb
  exact Or.inr (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr
    (hj.trans_lt (Finset.mem_range.mp hm)),he,ht⟩)

end Back

end Tide
end RankBand
end PMix.Fixed
