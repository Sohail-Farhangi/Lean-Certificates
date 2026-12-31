module

public import PCoeff.CoilTest

/-! # Switch sequence: pair37 -/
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

theorem pair37
    {d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ d₁₀ : Fin k}
    {A₁ B₁ A₂ B₂ : List (Fin k)}
    (hs : Solitary r)
    (h₀ : Realm r a b
      (A₁ ++ d₁ :: d₂ :: d₃ :: A₂ ++ d₄ :: d₅ :: d₆ :: d₇ :: d₈ :: d₉ :: d₁₀ :: P)
      (B₁ ++ d₃ :: d₂ :: d₁ :: B₂ ++ d₁₀ :: d₉ :: d₈ :: d₇ :: d₆ :: d₅ :: d₄ :: Q))
    (he₂ : A₂.Perm B₂) : False := by
  have h₁ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₁) (j:=d₇)
    (A:=A₁ ++ []) (B:=d₂ :: d₃ :: A₂ ++ d₄ :: d₅ :: d₆ :: []) (C:=d₈ :: d₉ :: d₁₀ :: P)
    (D:=B₁ ++ d₃ :: d₂ :: []) (E:=B₂ ++ d₁₀ :: d₉ :: d₈ :: []) (F:=d₆ :: d₅ :: d₄ :: Q)
    (by simpa using h₀)
  have h₂ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₃) (j:=d₄)
    (A:=d₂ :: []) (B:=A₂ ++ []) (C:=d₅ :: d₆ :: d₇ :: A₁ ++ d₁ :: d₈ :: d₉ :: d₁₀ :: P)
    (D:=B₂ ++ d₁₀ :: d₉ :: d₈ :: d₇ :: B₁ ++ []) (E:=d₂ :: d₁ :: d₆ :: d₅ :: []) (F:=Q)
    (by simpa using h₁)
  have h₃ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₅) (j:=d₁₀)
    (A:=A₂ ++ d₄ :: d₂ :: d₃ :: []) (B:=d₆ :: d₇ :: A₁ ++ d₁ :: d₈ :: d₉ :: []) (C:=P)
    (D:=d₂ :: d₁ :: d₆ :: []) (E:=d₄ :: B₂ ++ []) (F:=d₉ :: d₈ :: d₇ :: B₁ ++ d₃ :: Q)
    (by simpa using h₂)
  have h₄ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₁) (j:=d₈)
    (A:=d₆ :: d₇ :: A₁ ++ []) (B:=[]) (C:=d₉ :: d₁₀ :: A₂ ++ d₄ :: d₂ :: d₃ :: d₅ :: P)
    (D:=d₄ :: B₂ ++ d₁₀ :: d₂ :: []) (E:=d₆ :: d₅ :: d₉ :: []) (F:=d₇ :: B₁ ++ d₃ :: Q)
    (by simpa using h₃)
  have h₅ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₉) (j:=d₂)
    (A:=d₈ :: d₆ :: d₇ :: A₁ ++ d₁ :: []) (B:=d₁₀ :: A₂ ++ d₄ :: []) (C:=d₃ :: d₅ :: P)
    (D:=d₆ :: d₅ :: []) (E:=d₈ :: d₄ :: B₂ ++ d₁₀ :: []) (F:=d₁ :: d₇ :: B₁ ++ d₃ :: Q)
    (by simpa using h₄)
  refine unit_test (a:=a) (b:=b) (i:=d₆)
    (A:=d₁₀ :: A₂ ++ d₄ :: d₂ :: d₈ :: []) (B:=d₈ :: d₄ :: B₂ ++ d₁₀ :: d₂ :: [])
    (C:=d₇ :: A₁ ++ d₁ :: d₉ :: d₃ :: d₅ :: P) (D:=d₅ :: d₉ :: d₁ :: d₇ :: B₁ ++ d₃ :: Q)
    hs (by simpa using h₅) ?_
  intro j
  simp [or_assoc,or_left_comm,or_comm,he₂.mem_iff]

end Coil
end Hinge
end Prism
end PMix.Fixed
