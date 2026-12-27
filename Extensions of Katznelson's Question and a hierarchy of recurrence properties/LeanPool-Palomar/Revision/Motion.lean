module
public import Revision.Diagonal

/-! The homeomorphism group, with uniform convergence of maps and inverses. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set TopologicalSpace Filter Topology Function


variable {Y : Type} [TopologicalSpace Y]
def Motion (Y : Type) [TopologicalSpace Y] := Y ≃ₜ Y
namespace Motion

instance : Group (Motion Y) := inferInstanceAs (Group (Y ≃ₜ Y))
def home (g : Motion Y) : Y ≃ₜ Y := g
def front (g : Motion Y) : C(Y,Y) := ⟨home g,(home g).continuous⟩
def join (g : Motion Y) := (front g,front g⁻¹)
instance : TopologicalSpace (Motion Y) := .induced join inferInstance
theorem emb : IsEmbedding (join (Y:=Y)) := by
  refine ⟨⟨rfl⟩,fun x y h => ?_⟩
  exact Homeomorph.ext (fun i => DFunLike.congr_fun (congrArg Prod.fst h) i)

instance [CompactSpace Y] [T2Space Y] : IsTopologicalGroup (Motion Y) where
  continuous_inv := by
    rw [emb.continuous_iff]
    convert continuous_swap.comp emb.continuous using 1
    ext x
    all_goals simp [join]
  continuous_mul := by
    rw [emb.continuous_iff]
    have hx := (emb (Y:=Y)).continuous.comp (continuous_fst (Y:=Motion Y))
    have hy := (emb (Y:=Y)).continuous.comp (continuous_snd (X:=Motion Y))
    convert (hx.fst.compCM hy.fst).prodMk (hy.snd.compCM hx.snd) using 1
    funext ⟨x,y⟩
    simp only [Function.comp_apply,join,mul_inv_rev]
    rfl

instance [SecondCountableTopology C(Y,Y)] : SecondCountableTopology (Motion Y) :=
  emb.secondCountableTopology

def go (T : System Y) (i : ℤ) : Motion Y := T.homeo i

theorem go_add (T : System Y) (i j : ℤ) : go T (i+j) = go T i * go T j :=
  Homeomorph.ext (T.add i j)
theorem go_pow (T : System Y) (n : ℕ) : (go T 1)^n = go T n := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero]; exact (Homeomorph.ext T.zero).symm
  | succ n ih => rw [pow_succ,ih,← go_add,Nat.cast_succ]

end Motion

end Katznelson.Hull
end
