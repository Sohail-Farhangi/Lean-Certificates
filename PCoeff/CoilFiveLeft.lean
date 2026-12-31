module

public import PCoeff.CoilTest

/-! # Switch sequence: fiveLeft -/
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

theorem fiveLeft
    {d₁ d₂ d₃ d₄ d₅ d₆ d₇ : Fin k}
    {A₁ B₁ A₂ B₂ A₃ B₃ : List (Fin k)}
    (hs : Solitary r)
    (h₀ : Realm r a b
      (A₁ ++ d₆ :: A₂ ++ d₇ :: A₃ ++ d₁ :: d₂ :: d₃ :: d₄ :: d₅ :: P)
      (B₁ ++ d₇ :: B₂ ++ d₆ :: B₃ ++ d₅ :: d₄ :: d₃ :: d₂ :: d₁ :: Q))
    (he₃ : A₃.Perm B₃)
    (he₂ : A₂.Perm B₂)
    (he₁ : A₁.Perm B₁) : False := by
  have h₁ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₆) (j:=d₃)
    (A:=A₁ ++ []) (B:=A₂ ++ d₇ :: A₃ ++ d₁ :: d₂ :: []) (C:=d₄ :: d₅ :: P)
    (D:=B₁ ++ d₇ :: B₂ ++ []) (E:=B₃ ++ d₅ :: d₄ :: []) (F:=d₂ :: d₁ :: Q)
    (by simpa using h₀)
  have h₂ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₇) (j:=d₁)
    (A:=A₂ ++ []) (B:=A₃ ++ []) (C:=d₂ :: d₃ :: A₁ ++ d₆ :: d₄ :: d₅ :: P)
    (D:=B₃ ++ d₅ :: d₄ :: d₃ :: B₁ ++ []) (E:=B₂ ++ d₆ :: d₂ :: []) (F:=Q)
    (by simpa using h₁)
  have h₃ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₂) (j:=d₅)
    (A:=A₃ ++ d₁ :: A₂ ++ d₇ :: []) (B:=d₃ :: A₁ ++ d₆ :: d₄ :: []) (C:=P)
    (D:=B₂ ++ d₆ :: []) (E:=d₁ :: B₃ ++ []) (F:=d₄ :: d₃ :: B₁ ++ d₇ :: Q)
    (by simpa using h₂)
  have h₄ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₄) (j:=d₇)
    (A:=d₃ :: A₁ ++ d₆ :: []) (B:=d₅ :: A₃ ++ d₁ :: A₂ ++ []) (C:=d₂ :: P)
    (D:=d₁ :: B₃ ++ d₅ :: B₂ ++ d₆ :: d₂ :: []) (E:=d₃ :: B₁ ++ []) (F:=Q)
    (by simpa using h₃)
  refine unit_test (a:=a) (b:=b) (i:=d₆)
    (A:=d₅ :: A₃ ++ d₁ :: A₂ ++ d₇ :: d₃ :: A₁ ++ []) (B:=d₃ :: B₁ ++ d₇ :: d₁ :: B₃ ++ d₅ :: B₂ ++ [])
    (C:=d₄ :: d₂ :: P) (D:=d₂ :: d₄ :: Q)
    hs (by simpa using h₄) ?_
  intro j
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,he₃.mem_iff,he₂.mem_iff,he₁.mem_iff]

  tauto

end Coil
end Hinge
end Prism
end PMix.Fixed
