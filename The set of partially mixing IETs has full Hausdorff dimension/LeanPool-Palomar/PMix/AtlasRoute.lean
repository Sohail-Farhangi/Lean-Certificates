module

public import PMix.Atlas
public import PMix.Stage

/-! # The actual arrow path belonging to every finite prefix -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy PMix.SectionMap Matrix Set
open scoped Matrix
namespace PMix.Reversal.Atlas

variable {n : ℕ} (U : Atlas n)

def path (w : List (Fin U.L.m)) : List (Arrow (Fin (n+2))) :=
  w.flatMap (fun i ↦ expand (U.L.label i).val)

theorem path_walk (w : List (Fin U.L.m)) :
    Walk (reversal (n+1)) (U.path w) (reversal (n+1)) := by
  have hw (v : List U.M.Letter) :
      Walk (reversal (n+1)) (expand v) (reversal (n+1)) := by
    induction v with
    | nil => exact .nil _
    | cons i v ih =>
      exact (segment_walk U.M.left U.M.right i.property.1).append ih
  induction w with
  | nil => exact .nil _
  | cons i w ih => exact (hw (U.L.label i).val).append ih

theorem path_matrix (w : List (Fin U.L.m)) :
    product ℝ (U.path w) = multiply U.family.A w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change product ℝ (expand (U.L.label i).val ++ U.path w) =
      U.family.A i * multiply U.family.A w
    rw [product_append]
    exact congrArg₂ (· * ·) (product_expand (show List U.M.Letter from (U.L.label i).val)) ih

def route (ω : ℕ → Fin U.L.m) (b : ℕ) := start n ++ U.path (word ω b)

theorem route_walk (ω : ℕ → Fin U.L.m) (b : ℕ) :
    Walk (evenRows n) (U.route ω b) (reversal (n+1)) :=
  (even_to_reversal n).append (U.path_walk _)

theorem route_matrix (ω : ℕ → Fin U.L.m) (b : ℕ) :
    product ℝ (U.route ω b) = U.family.initial * multiply U.family.A (word ω b) := by
  rw [route,product_append,path_matrix]
  rfl

theorem route_height (ω : ℕ → Fin U.L.m) (b : ℕ) :
    Window.height U.family.A U.family.initialHeight ω b =
    (1 : Row (n+2)) ᵥ* product ℝ (U.route ω b) := by
  rw [Window.height,Family.initialHeight,vecMul_vecMul,U.route_matrix]

end PMix.Reversal.Atlas
