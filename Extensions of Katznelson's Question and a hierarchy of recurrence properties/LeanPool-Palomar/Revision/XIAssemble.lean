module
public import Revision.XISymbols
public import Revision.XITensor

/-! The target with no derivatives lies in the rational span of joint symbols at independent jets. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I E : Type} [Fintype I] [Fintype E] {g : R} {w : I → ℕ} {q : E → I → R}

def direct (w : I → ℕ) (q : E → I → R) (x y : I → ℚ) (r : Rows I) : ℚ :=
  ∑ e, ∏ i, ordinary (w (r.1 i)) (q e (r.1 i)) (r.2 i) (x i) (y i)

theorem direct_span (hg : 0 < g.natDegree) (hw : ∀ i, w i ≠ 1)
    (hd : ∀ e i, w i = 0 → g ∣ q e i) (x y : I → ℚ) :
    direct w q x y ∈ Submodule.span ℚ (Set.range
      (symbols w q : (I → Jet ℚ) → Rows I → ℚ)) := by
  classical
  let U := Submodule.span ℚ (Set.range (symbols w q : (I → Jet ℚ) → Rows I → ℚ))
  let a (i : I) (z : Jet ℚ) (j : Rows I × E) :=
    entry (w (j.1.1 i)) (q j.2 (j.1.1 i)) (j.1.2 i) z
  let b (i : I) (j : Rows I × E) :=
    ordinary (w (j.1.1 i)) (q j.2 (j.1.1 i)) (j.1.2 i) (x i) (y i)
  have h (i : I) : b i ∈ Submodule.span ℚ (Set.range (a i)) :=
    jet_span (q := fun j : Rows I × E => q j.2 (j.1.1 i))
      (w := fun j : Rows I × E => w (j.1.1 i)) hg (fun _ => hw _) (fun _ => hd _ _)
      (fun j => j.1.2 i) (x i) (y i)
  let F : (Rows I × E → ℚ) →ₗ[ℚ] (Rows I → ℚ) :=
    { toFun := fun u r => ∑ e, u (r,e)
      map_add' := by intros; ext; simp [Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum] }
  have hF : Submodule.span ℚ
      (Set.range fun z : I → Jet ℚ => fun j => ∏ i, a i (z i) j) ≤ U.comap F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    exact Submodule.subset_span (s := Set.range
      (symbols w q : (I → Jet ℚ) → Rows I → ℚ)) ⟨z,rfl⟩
  exact hF (tensor_span a b h univ)


end Katznelson.Substitutions
end
