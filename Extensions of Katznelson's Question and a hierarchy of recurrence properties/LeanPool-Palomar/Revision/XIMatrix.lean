module
public import Revision.XIField
public import Revision.XITransfer

/-! Global jet matrix, and its image on the open configuration stratum. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I E : Type} [Fintype I] [Fintype E] {g : R} {w : I → ℕ} {q : E → I → R}

abbrev Input (g : R) := {f : R // Allowed g f}
def matrix (w : I → ℕ) (q : E → I → R) (f : R) : Rows I → M I :=
  atJets w q X (f.map (algebraMap ℚ (M I)))

theorem local_matrix (g : R) (k : ℕ) (f : Input g) :
    atJets w q (fun i => loc g I (X i)) (f.val.map (algebraMap ℚ (Space g I))) ∈
      Submodule.span (Space g I) (Set.range fun u : Input g =>
        liftVector (Space g I) (denom g I ^ k • matrix w q u.val)) := by
  classical
  let U := Submodule.span (Space g I) (Set.range fun u : Input g =>
    liftVector (Space g I) (denom g I ^ k • matrix w q u.val))
  have he : IsUnit (loc g I (denom g I) ^ k) :=
    IsLocalization.Away.algebraMap_pow_isUnit (denom g I) k
  obtain ⟨t,ht⟩ := isUnit_iff_exists_inv.mp he
  have hh : liftVector (Space g I) (denom g I ^ k • matrix w q f.val) ∈ U :=
    Submodule.subset_span ⟨f,rfl⟩
  convert U.smul_mem t hh using 1
  funext r
  change _ = t * loc g I (denom g I ^ k * matrix w q f.val r)
  rw [map_mul,map_pow,← mul_assoc,mul_comm t,ht,one_mul]
  simp only [atJets,matrix,symbols_map,jetMap_Q]


end Katznelson.Substitutions
end
