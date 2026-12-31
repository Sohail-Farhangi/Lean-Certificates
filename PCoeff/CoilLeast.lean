module

public import PCoeff.CoilPrefix

/-! # Minimizing the two interior distances in a fixed prefix -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {a b c d e : Fin k} {C D E F : List (Fin k)}


namespace Coil
variable {P Q X Y L R M N : List (Fin k)}

variable {n m : ℕ} {J K P₁ P₂ Q₁ Q₂ : List (Fin k)}


def Distance (r : Rows (Fin k)) (a b : Fin k) (n : ℕ) (X Y : List (Fin k)) (m : ℕ) :=
  ∃ i j A B L R, Prefix r a b n X Y (A ++ j :: (L ++ [i])) (B ++ i :: (R ++ [j])) ∧
    L.length + R.length = m

def Least (r : Rows (Fin k)) (a b : Fin k) (n : ℕ) (X Y : List (Fin k)) (m : ℕ) :=
  ∀ t < m, ¬Distance r a b n X Y t

theorem Least.top (h : Least r a b n X Y ((U++d::V).length + R.length))
    (hp : Prefix r a b n X Y (A ++ j :: ((U++d::V) ++ [i]))
      ((C++d::D) ++ i :: (R ++ [j]))) : False := by
  have ha : Prefix r a b n X Y ((A ++ j :: U) ++ d :: (V ++ i :: []))
      (C ++ d :: (D ++ i :: (R ++ [j]))) := by simpa using hp
  refine h (U.length + R.length) (by simp) ?_
  exact ⟨d,j,V++i::A,D++i::C,U,R,by simpa using ha.switch,rfl⟩

theorem Least.bot (h : Least r a b n X Y (L.length + (U++d::V).length))
    (hp : Prefix r a b n X Y ((C++d::D) ++ j :: (L ++ [i]))
      (B ++ i :: ((U++d::V) ++ [j]))) : False := by
  have ha : Prefix r a b n X Y (C ++ d :: (D ++ j :: (L ++ [i])))
      ((B ++ i :: U) ++ d :: (V ++ j :: [])) := by simpa using hp
  refine h (L.length + U.length) (by simp) ?_
  exact ⟨i,d,D++j::C,V++j::B,L,U,by simpa using ha.switch,rfl⟩

end Coil
end Hinge
end Prism
end PMix.Fixed
