module
public import Revision.XIPositive
public import Revision.XIRecover

/-! Every rational relation on the jet symbols survives ordinary substitution. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {J : Type} [Fintype J] {g : R} {w : J → ℕ} {c : J → ℚ} {q : J → R} {s : J → Bool}

theorem relation (hg : 0 < g.natDegree) (hw : ∀ j, w j ≠ 1)
    (hd : ∀ j, w j = 0 → g ∣ q j)
    (h : ∀ z : Jet ℚ, ∑ j, c j * entry (w j) (q j) (s j) z = 0) (x y : ℚ) :
    ∑ j, c j * ordinary (w j) (q j) (s j) x y = 0 := by
  let v j := c j * ordinary (w j) (q j) (s j) x y
  have hv (j : J) : v j = ∑ k ∈ univ.image w, y ^ k *
      (if s j = false ∧ w j = k then c j * (q j).eval x else 0) := by
    rw [Finset.sum_eq_single (w j)]
    · cases hs : s j <;> simp [v,hs,ordinary,Polynomial.coe_aeval_eq_eval]
      ring
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  change ∑ j, v j = 0
  simp_rw [hv]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k hk
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hk
  rw [← Finset.mul_sum]
  by_cases e : w a = 0
  · rw [e,recover_zero hg hw hd h,mul_zero]
  have h1 := hw a
  rw [recover_large h x _ (by omega : 2 ≤ w a),mul_zero]

theorem jet_span (hg : 0 < g.natDegree) (hw : ∀ j, w j ≠ 1)
    (hd : ∀ j, w j = 0 → g ∣ q j) (s : J → Bool) (x y : ℚ) :
    (fun j => ordinary (w j) (q j) (s j) x y) ∈
      Submodule.span ℚ (Set.range fun z : Jet ℚ => fun j => entry (w j) (q j) (s j) z) := by
  apply dual_mem
  intro L hL
  obtain ⟨c,hc⟩ := dual_coordinates L
  rw [hc]
  apply relation hg hw hd _ x y
  intro z
  rw [← hc (fun j => entry (w j) (q j) (s j) z)]
  exact hL _ (Submodule.subset_span ⟨z,rfl⟩)


end Katznelson.Substitutions
end
