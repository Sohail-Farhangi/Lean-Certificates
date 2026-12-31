module

public import PCoeff.CoilTest

/-! # Switch sequence: pair33 -/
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

theorem pair33
    {d₁ d₂ d₃ d₄ d₅ d₆ : Fin k}
    {A₁ B₁ A₂ B₂ : List (Fin k)}
    (hs : Solitary r)
    (h₀ : Realm r a b
      (A₁ ++ d₁ :: d₂ :: d₃ :: A₂ ++ d₄ :: d₅ :: d₆ :: P)
      (B₁ ++ d₃ :: d₂ :: d₁ :: B₂ ++ d₆ :: d₅ :: d₄ :: Q))
    (he₂ : A₂.Perm B₂) : False := by
  have h₁ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₁) (j:=d₅)
    (A:=A₁ ++ []) (B:=d₂ :: d₃ :: A₂ ++ d₄ :: []) (C:=d₆ :: P)
    (D:=B₁ ++ d₃ :: d₂ :: []) (E:=B₂ ++ d₆ :: []) (F:=d₄ :: Q)
    (by simpa using h₀)
  have h₂ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₃) (j:=d₄)
    (A:=d₂ :: []) (B:=A₂ ++ []) (C:=d₅ :: A₁ ++ d₁ :: d₆ :: P)
    (D:=B₂ ++ d₆ :: d₅ :: B₁ ++ []) (E:=d₂ :: d₁ :: []) (F:=Q)
    (by simpa using h₁)
  have h₃ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₁) (j:=d₆)
    (A:=A₂ ++ d₄ :: d₂ :: d₃ :: d₅ :: A₁ ++ []) (B:=[]) (C:=P)
    (D:=d₂ :: []) (E:=d₄ :: B₂ ++ []) (F:=d₅ :: B₁ ++ d₃ :: Q)
    (by simpa using h₂)
  refine unit_test (a:=a) (b:=b) (i:=d₂)
    (A:=d₆ :: A₂ ++ d₄ :: []) (B:=d₄ :: B₂ ++ d₆ :: [])
    (C:=d₃ :: d₅ :: A₁ ++ d₁ :: P) (D:=d₁ :: d₅ :: B₁ ++ d₃ :: Q)
    hs (by simpa using h₃) ?_
  intro j
  simp [or_left_comm,or_comm,he₂.mem_iff]

end Coil
end Hinge
end Prism
end PMix.Fixed
