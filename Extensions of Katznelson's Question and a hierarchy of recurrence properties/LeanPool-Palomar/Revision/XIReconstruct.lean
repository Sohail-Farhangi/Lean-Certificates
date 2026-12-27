module
public import Revision.XIMatrix
public import Revision.XIAssemble

/-! Uniform reconstruction on all rows, after allowing a fixed amount of vanishing on each generator. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I E : Type} [Fintype I] [Fintype E] {g : R} {w : I → ℕ} {q : E → I → R}

def outputs (g : R) (w : I → ℕ) (q : E → I → R) (k : ℕ) :
    Submodule (M I) (Rows I → M I) :=
  Submodule.span (M I) (Set.range fun f : Input g => denom g I ^ k • matrix w q f.val)

theorem reconstruct (hg : g ≠ 0) (w : I → ℕ) (q : E → I → R) (k : ℕ) :
    ∃ n : ℕ, ∀ p : Rows I → M I,
      (∀ x : I → ℚ, (fun r => eval x (p r)) ∈ Submodule.span ℚ
        (Set.range (symbols w q : (I → Jet ℚ) → Rows I → ℚ))) →
      (∀ r, denom g I ^ n ∣ p r) → p ∈ outputs g w q k := by
  classical
  apply lattice (B := Space g I) (denom g I) (denom_ne I hg)
    (fun f : Input g => denom g I ^ k • matrix w q f.val) (symbols w q)
  intro z
  let y := fun i => loc g I (X i)
  let u := fun i => jetMap (algebraMap ℚ (Space g I)) (z i)
  obtain ⟨b,hb⟩ := hermite _ y (loc_eval g) (loc_diff g) u
  let T := Submodule.span (Space g I) (Set.range fun f : Input g =>
    liftVector (Space g I) (denom g I ^ k • matrix w q f.val))
  have ht := rational_jets (w := w) (q := q) g y T
    (fun f hf => local_matrix g k ⟨f,hf⟩) b
  unfold atJets at ht
  simp only [hb] at ht
  convert ht using 1
  funext r
  change loc g I (algebraMap ℚ (M I) (symbols w q z r)) = _
  rw [(loc g I).map_rat_algebraMap,symbols_map]

end Katznelson.Substitutions
end
