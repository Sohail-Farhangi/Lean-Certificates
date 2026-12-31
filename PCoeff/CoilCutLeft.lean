module

public import PCoeff.CoilTest

/-! # Switch sequence: cutLeft -/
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
theorem cutLeft
    {d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ d₁₀ : Fin k}
    {A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ : List (Fin k)}
    (h₀ : Realm r a b
      (A₁ ++ d₉ :: A₂ ++ d₁₀ :: A₄ ++ d₁ :: d₂ :: d₃ :: d₄ :: A₃ ++ d₅ :: d₆ :: d₇ :: d₈ :: P)
      (B₁ ++ d₁₀ :: B₂ ++ d₉ :: B₄ ++ d₈ :: d₇ :: d₆ :: d₅ :: B₃ ++ d₄ :: d₃ :: d₂ :: d₁ :: Q)) :
    Realm r a b
      (A₁ ++ d₉ :: A₂ ++ d₁₀ :: A₄ ++ d₁ :: d₈ :: d₃ :: d₆ :: A₃ ++ d₅ :: d₄ :: d₇ :: d₂ :: P)
      (B₁ ++ d₁₀ :: B₂ ++ d₉ :: B₄ ++ d₈ :: d₁ :: d₆ :: d₃ :: B₃ ++ d₄ :: d₅ :: d₂ :: d₇ :: Q) := by
  have h₁ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₁₀) (j:=d₂)
    (A:=A₁ ++ d₉ :: A₂ ++ []) (B:=A₄ ++ d₁ :: []) (C:=d₃ :: d₄ :: A₃ ++ d₅ :: d₆ :: d₇ :: d₈ :: P)
    (D:=B₁ ++ []) (E:=B₂ ++ d₉ :: B₄ ++ d₈ :: d₇ :: d₆ :: d₅ :: B₃ ++ d₄ :: d₃ :: []) (F:=d₁ :: Q)
    (by simpa using h₀)
  have h₂ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₉) (j:=d₅)
    (A:=A₄ ++ d₁ :: d₂ :: A₁ ++ []) (B:=A₂ ++ d₁₀ :: d₃ :: d₄ :: A₃ ++ []) (C:=d₆ :: d₇ :: d₈ :: P)
    (D:=B₂ ++ []) (E:=B₄ ++ d₈ :: d₇ :: d₆ :: []) (F:=B₃ ++ d₄ :: d₃ :: d₂ :: B₁ ++ d₁₀ :: d₁ :: Q)
    (by simpa using h₁)
  have h₃ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₄) (j:=d₁)
    (A:=A₂ ++ d₁₀ :: d₃ :: []) (B:=A₃ ++ d₅ :: A₄ ++ []) (C:=d₂ :: A₁ ++ d₉ :: d₆ :: d₇ :: d₈ :: P)
    (D:=B₄ ++ d₈ :: d₇ :: d₆ :: d₅ :: B₂ ++ d₉ :: B₃ ++ []) (E:=d₃ :: d₂ :: B₁ ++ d₁₀ :: []) (F:=Q)
    (by simpa using h₂)
  have h₄ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₁) (j:=d₆)
    (A:=A₃ ++ d₅ :: A₄ ++ []) (B:=A₂ ++ d₁₀ :: d₃ :: d₄ :: d₂ :: A₁ ++ d₉ :: []) (C:=d₇ :: d₈ :: P)
    (D:=d₃ :: d₂ :: B₁ ++ d₁₀ :: []) (E:=B₄ ++ d₈ :: d₇ :: []) (F:=d₅ :: B₂ ++ d₉ :: B₃ ++ d₄ :: Q)
    (by simpa using h₃)
  have h₅ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₃) (j:=d₉)
    (A:=A₂ ++ d₁₀ :: []) (B:=d₄ :: d₂ :: A₁ ++ []) (C:=d₆ :: A₃ ++ d₅ :: A₄ ++ d₁ :: d₇ :: d₈ :: P)
    (D:=B₄ ++ d₈ :: d₇ :: d₆ :: []) (E:=d₂ :: B₁ ++ d₁₀ :: d₁ :: d₅ :: B₂ ++ []) (F:=B₃ ++ d₄ :: Q)
    (by simpa using h₄)
  have h₆ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₁₀) (j:=d₅)
    (A:=d₄ :: d₂ :: A₁ ++ d₉ :: A₂ ++ []) (B:=d₃ :: d₆ :: A₃ ++ []) (C:=A₄ ++ d₁ :: d₇ :: d₈ :: P)
    (D:=d₂ :: B₁ ++ []) (E:=d₁ :: []) (F:=B₂ ++ d₉ :: B₄ ++ d₈ :: d₇ :: d₆ :: d₃ :: B₃ ++ d₄ :: Q)
    (by simpa using h₅)
  have h₇ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₂) (j:=d₈)
    (A:=d₃ :: d₆ :: A₃ ++ d₅ :: d₄ :: []) (B:=A₁ ++ d₉ :: A₂ ++ d₁₀ :: A₄ ++ d₁ :: d₇ :: []) (C:=P)
    (D:=d₁ :: d₅ :: []) (E:=B₁ ++ d₁₀ :: B₂ ++ d₉ :: B₄ ++ []) (F:=d₇ :: d₆ :: d₃ :: B₃ ++ d₄ :: Q)
    (by simpa using h₆)
  have h₈ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₇) (j:=d₄)
    (A:=A₁ ++ d₉ :: A₂ ++ d₁₀ :: A₄ ++ d₁ :: []) (B:=d₈ :: d₃ :: d₆ :: A₃ ++ d₅ :: []) (C:=d₂ :: P)
    (D:=B₁ ++ d₁₀ :: B₂ ++ d₉ :: B₄ ++ d₈ :: d₁ :: d₅ :: d₂ :: []) (E:=d₆ :: d₃ :: B₃ ++ []) (F:=Q)
    (by simpa using h₇)
  have h₉ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₄) (j:=d₁)
    (A:=d₈ :: d₃ :: d₆ :: A₃ ++ d₅ :: []) (B:=A₁ ++ d₉ :: A₂ ++ d₁₀ :: A₄ ++ []) (C:=d₇ :: d₂ :: P)
    (D:=d₆ :: d₃ :: B₃ ++ []) (E:=B₁ ++ d₁₀ :: B₂ ++ d₉ :: B₄ ++ d₈ :: []) (F:=d₅ :: d₂ :: d₇ :: Q)
    (by simpa using h₈)
  simpa using h₉

end Coil
end Hinge
end Prism
end PMix.Fixed
