module

public import PCoeff.CoilTest

/-! # Switch sequence: cutRight -/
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

/-- Adapted from Fickenscher, arXiv:1212.6742, Section 4, Case 1. -/
theorem cutRight
    {d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ d₁₀ : Fin k}
    {A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ : List (Fin k)}
    (h₀ : Realm r a b
      (A₁ ++ d₁ :: d₂ :: d₃ :: d₄ :: A₃ ++ d₅ :: d₆ :: d₇ :: d₈ :: A₄ ++ d₉ :: A₂ ++ d₁₀ :: P)
      (B₁ ++ d₈ :: d₇ :: d₆ :: d₅ :: B₃ ++ d₄ :: d₃ :: d₂ :: d₁ :: B₄ ++ d₁₀ :: B₂ ++ d₉ :: Q)) :
    Realm r a b
      (A₁ ++ d₁ :: d₈ :: d₃ :: d₆ :: A₃ ++ d₅ :: d₄ :: d₇ :: d₂ :: A₄ ++ d₉ :: A₂ ++ d₁₀ :: P)
      (B₁ ++ d₈ :: d₁ :: d₆ :: d₃ :: B₃ ++ d₄ :: d₅ :: d₂ :: d₇ :: B₄ ++ d₁₀ :: B₂ ++ d₉ :: Q) := by
  have h₁ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₃) (j:=d₁₀)
    (A:=A₁ ++ d₁ :: d₂ :: []) (B:=d₄ :: A₃ ++ d₅ :: d₆ :: d₇ :: d₈ :: A₄ ++ d₉ :: A₂ ++ []) (C:=P)
    (D:=B₁ ++ d₈ :: d₇ :: d₆ :: d₅ :: B₃ ++ d₄ :: []) (E:=d₂ :: d₁ :: B₄ ++ []) (F:=B₂ ++ d₉ :: Q)
    (by simpa using h₀)
  have h₂ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₇) (j:=d₉)
    (A:=d₄ :: A₃ ++ d₅ :: d₆ :: []) (B:=d₈ :: A₄ ++ []) (C:=A₂ ++ d₁₀ :: A₁ ++ d₁ :: d₂ :: d₃ :: P)
    (D:=d₂ :: d₁ :: B₄ ++ d₁₀ :: B₁ ++ d₈ :: []) (E:=d₆ :: d₅ :: B₃ ++ d₄ :: d₃ :: B₂ ++ []) (F:=Q)
    (by simpa using h₁)
  have h₃ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₅) (j:=d₂)
    (A:=d₈ :: A₄ ++ d₉ :: d₄ :: A₃ ++ []) (B:=d₆ :: d₇ :: A₂ ++ d₁₀ :: A₁ ++ d₁ :: []) (C:=d₃ :: P)
    (D:=d₆ :: []) (E:=B₃ ++ d₄ :: d₃ :: B₂ ++ d₉ :: []) (F:=d₁ :: B₄ ++ d₁₀ :: B₁ ++ d₈ :: d₇ :: Q)
    (by simpa using h₂)
  have h₄ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₂) (j:=d₈)
    (A:=d₆ :: d₇ :: A₂ ++ d₁₀ :: A₁ ++ d₁ :: []) (B:=[]) (C:=A₄ ++ d₉ :: d₄ :: A₃ ++ d₅ :: d₃ :: P)
    (D:=B₃ ++ d₄ :: d₃ :: B₂ ++ d₉ :: []) (E:=d₆ :: d₅ :: d₁ :: B₄ ++ d₁₀ :: B₁ ++ []) (F:=d₇ :: Q)
    (by simpa using h₃)
  have h₅ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₆) (j:=d₄)
    (A:=d₈ :: []) (B:=d₇ :: A₂ ++ d₁₀ :: A₁ ++ d₁ :: d₂ :: A₄ ++ d₉ :: []) (C:=A₃ ++ d₅ :: d₃ :: P)
    (D:=[]) (E:=d₅ :: d₁ :: B₄ ++ d₁₀ :: B₁ ++ d₈ :: B₃ ++ []) (F:=d₃ :: B₂ ++ d₉ :: d₂ :: d₇ :: Q)
    (by simpa using h₄)
  have h₆ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₁) (j:=d₄)
    (A:=d₇ :: A₂ ++ d₁₀ :: A₁ ++ []) (B:=d₂ :: A₄ ++ d₉ :: []) (C:=d₈ :: d₆ :: A₃ ++ d₅ :: d₃ :: P)
    (D:=d₅ :: []) (E:=B₄ ++ d₁₀ :: B₁ ++ d₈ :: B₃ ++ []) (F:=d₆ :: d₃ :: B₂ ++ d₉ :: d₂ :: d₇ :: Q)
    (by simpa using h₅)
  have h₇ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₉) (j:=d₇)
    (A:=d₂ :: A₄ ++ []) (B:=d₄ :: []) (C:=A₂ ++ d₁₀ :: A₁ ++ d₁ :: d₈ :: d₆ :: A₃ ++ d₅ :: d₃ :: P)
    (D:=B₄ ++ d₁₀ :: B₁ ++ d₈ :: B₃ ++ d₄ :: d₅ :: d₁ :: d₆ :: d₃ :: B₂ ++ []) (E:=d₂ :: []) (F:=Q)
    (by simpa using h₆)
  have h₈ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₈) (j:=d₅)
    (A:=d₄ :: d₇ :: d₂ :: A₄ ++ d₉ :: A₂ ++ d₁₀ :: A₁ ++ d₁ :: []) (B:=d₆ :: A₃ ++ []) (C:=d₃ :: P)
    (D:=d₂ :: d₇ :: B₄ ++ d₁₀ :: B₁ ++ []) (E:=B₃ ++ d₄ :: []) (F:=d₁ :: d₆ :: d₃ :: B₂ ++ d₉ :: Q)
    (by simpa using h₇)
  have h₉ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₁₀) (j:=d₃)
    (A:=d₆ :: A₃ ++ d₅ :: d₄ :: d₇ :: d₂ :: A₄ ++ d₉ :: A₂ ++ []) (B:=A₁ ++ d₁ :: d₈ :: []) (C:=P)
    (D:=B₃ ++ d₄ :: d₅ :: d₂ :: d₇ :: B₄ ++ []) (E:=B₁ ++ d₈ :: d₁ :: d₆ :: []) (F:=B₂ ++ d₉ :: Q)
    (by simpa using h₈)
  simpa using h₉

end Coil
end Hinge
end Prism
end PMix.Fixed
