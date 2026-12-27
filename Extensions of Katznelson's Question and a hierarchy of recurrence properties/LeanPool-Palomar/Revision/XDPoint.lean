module
public import Revision.XISplit
public import Revision.XIJetMap
public import Revision.XDOperate

/-! The multivariate symbol whose evaluation is the weighted polynomial action. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I E : Type} {f g : R} {w : I → ℕ} {q : E → I → R}

abbrev Arg (I : Type) := I × Bool
abbrev Form (I : Type) := MvPolynomial (Arg I) (M I)

def takeD (s : Bool) (q : R) := if s then Polynomial.derivative q else q
def point (I : Type) (f : R) (a : Arg I) : M I := atX a.1 (takeD a.2 f)

theorem point_add (f v : R) (t : ℚ) (a : Arg I) :
    point I (f + t • v) a = point I f a + point I v a * algebraMap ℚ (M I) t := by
  rcases a with ⟨i,_|_⟩ <;> simp [point,takeD] <;> rw [Algebra.smul_def,mul_comm,algebraMap_eq]

def localForm (i : I) (w : ℕ) (q : R) : Form I :=
  X (i,true) ^ w * Polynomial.aeval (X (i,false)) q

variable [Fintype I]
def whole (w : I → ℕ) (q : I → R) : Form I :=
  ∏ i, localForm i (w i) (q i)

theorem eval_whole (w : I → ℕ) (q : I → R) (f : R) :
    eval (point I f) (whole w q) = act w f (purePoly q) := by
  simp only [whole,localForm,map_prod,map_mul,map_pow,map_evalQ,eval_X,
    point,takeD,act_def,purePoly,multiplier,plug_atX,Finset.prod_mul_distrib]
  simp [atX,Polynomial.aeval_comp]


end Katznelson.Substitutions
end
