module
public import Revision.XCPNames
public import Revision.XCPReverse
public import Revision.XCPLaw

/-! The equivalence in §3.2, with the positive time convention on both sides. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory Paper
open scoped ENNReal BoundedContinuousFunction

open Lifting

def MR (R : Set ℕ) :=
  ∀ (Z : Process) (U : Set Z.Y), Z.Pos U →
    ∃ n ∈ R, 0 < n ∧ 0 < Z.μ (U ∩ Z.R n ⁻¹' U)

def Density (R : Set ℕ) :=
  ∀ A : Set ℤ, 0 < upperBanach A → ∃ n ∈ R, 0 < n ∧ (n : ℤ) ∈ Diff A

variable {R : Set ℕ}

theorem forward (hr : MR R) : Density R := by
  intro A hA
  obtain ⟨μ,he,hm⟩ := law A
  let T := shift A
  let Z : Process := ⟨Y A,inferInstance,μ,inferInstance,T,T.zero,T.add,he.1⟩
  have hp : 0 < (μ:Measure (Y A)) (one A) :=
    bot_lt_iff_ne_bot.mpr fun h => (hA.trans_le hm).ne' ((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr h)
  have ho : Z.Pos (one A) := ⟨(clopen A).isOpen.measurableSet,hp⟩
  obtain ⟨n,hn,hp',hh⟩ := hr Z (one A) ho
  by_contra h
  have ha : Independent A R := fun j hj hj' x hx hx' => h ⟨j,hj,hj',x,hx,hx'⟩
  change 0 < (μ : Measure (Y A)) (one A ∩ T n ⁻¹' one A) at hh
  exact hh.ne' (by rw [show one A ∩ T n ⁻¹' one A = ∅ from avoids A ha n hn hp',measure_empty])

theorem reverse (hd : Density R) : MR R := by
  intro Z A hA
  by_contra h
  have null (n : ℕ) (hn : n ∈ R) (hp : 0 < n) : Z.μ (A ∩ Z.R n ⁻¹' A) = 0 :=
    nonpos_iff_eq_zero.mp (le_of_not_gt fun hv => h ⟨n,hn,hp,hv⟩)
  have hs : ∀ᵐ x ∂Z.μ, Independent (orbit Z A x) R := by
    simp only [Independent,ae_all_iff]
    intro n hn hp i
    have hh := (Z.mp i).measure_preimage
      (hA.1.inter ((Z.mp n).measurable hA.1)).nullMeasurableSet
    rw [null n hn hp] at hh
    have ht : ∀ᵐ x ∂Z.μ, x ∉ Z.R i ⁻¹' (A ∩ Z.R n ⁻¹' A) := by
      rw [ae_iff]; simp only [not_not]; exact hh
    filter_upwards [ht] with x hx hi
    intro hh'
    exact hx ⟨hi,by rw [Set.mem_preimage,show Z.R n (Z.R i x) = Z.R (i+n) x by
      rw [← Z.add,add_comm]];exact hh'⟩
  have hp : 0 < Z.μ.real A := ENNReal.toReal_pos hA.2.ne' (measure_ne_top _ _)
  obtain ⟨x,hx,hm⟩ := visits (frac Z A) (fun n => (analyze Z hA.1 n).1)
    (between Z A) hp (fun n => (analyze Z hA.1 n).2) hs
  have ha : Positive (orbit Z A x) := by
    refine ⟨_,half_pos hp,fun N => ?_⟩
    obtain ⟨m,he,ht⟩ := hm N
    rw [frac_count,le_div_iff₀ (by positivity)] at ht
    exact ⟨m,he,0,ht⟩
  obtain ⟨n,hn,hn',i,hi,ht⟩ := hd _ ((positive_iff _).mpr ha)
  exact hx n hn hn' i hi ht

theorem correspondence (R : Set ℕ) : MR R ↔ Density R := ⟨forward,reverse⟩

end Katznelson.Correspondence
end
