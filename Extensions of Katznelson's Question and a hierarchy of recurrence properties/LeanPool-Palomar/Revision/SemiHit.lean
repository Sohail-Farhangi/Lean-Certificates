module
public import Revision.CountTests
public import Revision.FirstRank

/-! Bohr recurrence of a dense rotation, even with only separate continuity. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set TopologicalSpace Filter Topology Function


variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [SeparatelyContinuousMul G]

open Paper

def leftOrbit (a : G) : System G where
  run n x := a^n*x
  zero x := by simp
  add i j x := by rw [zpow_add,mul_assoc]
  cont n := continuous_const_mul _

omit [T2Space G] [CompactSpace G] in
theorem left_dense {a : G} (hd : DenseRange (fun n : ℤ => a^n)) :
    (leftOrbit a).Minimal := by
  intro x U hu hn
  have he : ((· * x) ⁻¹' U).Nonempty := by
    obtain ⟨y,hy⟩ := hn
    exact ⟨y*x⁻¹,by rwa [Set.mem_preimage,inv_mul_cancel_right]⟩
  exact hd.exists_mem_open (hu.preimage (continuous_mul_const x)) he

def steadies (a : G) (f : C(G,ℝ)) (ε : ℝ) (i : ℤ) :=
  ∀ z, |f (a^i*z) - f z| ≤ ε

omit [T2Space G] [CompactSpace G] [SeparatelyContinuousMul G] in
theorem doubles {a : G} {f : C(G,ℝ)} {ε : ℝ} {S : Set ℤ}
    (h : ∀ i ∈ S, steadies a f ε i) {n : ℤ} (hn : n ∈ Diff S) :
    steadies a f (ε+ε) n := by
  obtain ⟨i,hi,hj⟩ := hn
  intro z
  have hu := h i hi (a^n*z)
  rw [← mul_assoc,← zpow_add,abs_sub_comm] at hu
  exact (abs_sub_le _ _ _).trans (add_le_add hu (h _ hj z))

theorem dense_hits {a : G} (hd : DenseRange (fun n : ℤ => a^n)) {R : Set ℕ} (hb : Bohr R)
    {U : Set G} (ho : IsOpen U) (hu : 1 ∈ U) :
    ∃ n ∈ R, 0 < n ∧ a^n ∈ U := by
  obtain ⟨f,h₀,h₁,_⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := (1:G))) ho.isClosed_compl (Set.disjoint_left.mpr
      (by rintro _ rfl h; exact h hu))
  obtain ⟨V,hV,he,hm⟩ := uniform_patch hd f (ε:=1/8) (by norm_num)
  let S := {n : ℤ | a^n ∈ V}
  have ha := along_open (leftOrbit a) (left_dense hd) hV he 1
  simp only [leftOrbit,mul_one] at ha
  obtain ⟨B,hB⟩ := second_difference (positive_syndetic ha)
  obtain ⟨n,hn,hp,hf⟩ := hb B.d B.pos B.ε B.rad B.α
  have ht : (n:ℤ) ∈ Diff (Diff S) := hB (by intro i; simpa using hf i)
  have hst : ∀ j ∈ Diff S, steadies a f (1/8) j := by
    rintro j ⟨t,ht,htj⟩ z
    have hh := hm (a^(t+j)) htj (a^t) ht (a^(-t)*z)
    rwa [← mul_assoc,← mul_assoc,← zpow_add,← zpow_add,
      show t+j + -t = j by omega,add_neg_cancel,zpow_zero,one_mul] at hh
  refine ⟨n,hn,hp,?_⟩
  by_contra h
  have he' := doubles hst ht 1
  rw [mul_one,zpow_natCast,h₀ (Set.mem_singleton 1),h₁ h] at he'
  norm_num at he'

end Katznelson.Hull
end
