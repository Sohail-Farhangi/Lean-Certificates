module

public import PCoeff.CoilTest

/-! # Switch sequence: fiveRight -/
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

theorem fiveRight
    {d₁ d₂ d₃ d₄ d₅ d₆ d₇ : Fin k}
    {A₁ B₁ A₂ B₂ A₃ B₃ : List (Fin k)}
    (hs : Solitary r)
    (h₀ : Realm r a b
      (A₁ ++ d₁ :: d₂ :: d₃ :: d₄ :: d₅ :: A₃ ++ d₆ :: A₂ ++ d₇ :: P)
      (B₁ ++ d₅ :: d₄ :: d₃ :: d₂ :: d₁ :: B₃ ++ d₇ :: B₂ ++ d₆ :: Q))
    (he₁ : A₁.Perm B₁) : False := by
  have h₁ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₁) (j:=d₇)
    (A:=A₁ ++ []) (B:=d₂ :: d₃ :: d₄ :: d₅ :: A₃ ++ d₆ :: A₂ ++ []) (C:=P)
    (D:=B₁ ++ d₅ :: d₄ :: d₃ :: d₂ :: []) (E:=B₃ ++ []) (F:=B₂ ++ d₆ :: Q)
    (by simpa using h₀)
  have h₂ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₄) (j:=d₆)
    (A:=d₂ :: d₃ :: []) (B:=d₅ :: A₃ ++ []) (C:=A₂ ++ d₇ :: A₁ ++ d₁ :: P)
    (D:=B₃ ++ d₇ :: B₁ ++ d₅ :: []) (E:=d₃ :: d₂ :: d₁ :: B₂ ++ []) (F:=Q)
    (by simpa using h₁)
  have h₃ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₂) (j:=d₁)
    (A:=d₅ :: A₃ ++ d₆ :: []) (B:=d₃ :: d₄ :: A₂ ++ d₇ :: A₁ ++ []) (C:=P)
    (D:=d₃ :: []) (E:=[]) (F:=B₂ ++ d₆ :: B₃ ++ d₇ :: B₁ ++ d₅ :: d₄ :: Q)
    (by simpa using h₂)
  have h₄ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₇) (j:=d₅)
    (A:=d₃ :: d₄ :: A₂ ++ []) (B:=A₁ ++ d₁ :: []) (C:=A₃ ++ d₆ :: d₂ :: P)
    (D:=d₁ :: d₃ :: d₂ :: B₂ ++ d₆ :: B₃ ++ []) (E:=B₁ ++ []) (F:=d₄ :: Q)
    (by simpa using h₃)
  refine unit_test (a:=a) (b:=b) (i:=d₃)
    (A:=A₁ ++ d₁ :: d₅ :: []) (B:=B₁ ++ d₅ :: d₁ :: [])
    (C:=d₄ :: A₂ ++ d₇ :: A₃ ++ d₆ :: d₂ :: P) (D:=d₂ :: B₂ ++ d₆ :: B₃ ++ d₇ :: d₄ :: Q)
    hs (by simpa using h₄) ?_
  intro j
  simp [or_comm,he₁.mem_iff]

end Coil
end Hinge
end Prism
end PMix.Fixed
