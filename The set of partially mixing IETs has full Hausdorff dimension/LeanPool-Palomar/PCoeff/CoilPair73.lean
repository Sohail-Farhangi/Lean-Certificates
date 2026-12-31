module

public import PCoeff.CoilTest

/-! # Switch sequence: pair73 -/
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

theorem pair73
    {d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ d₁₀ : Fin k}
    {A₁ B₁ A₂ B₂ : List (Fin k)}
    (hs : Solitary r)
    (h₀ : Realm r a b
      (A₁ ++ d₁ :: d₂ :: d₃ :: d₄ :: d₅ :: d₆ :: d₇ :: A₂ ++ d₈ :: d₉ :: d₁₀ :: P)
      (B₁ ++ d₇ :: d₆ :: d₅ :: d₄ :: d₃ :: d₂ :: d₁ :: B₂ ++ d₁₀ :: d₉ :: d₈ :: Q))
    (he₂ : A₂.Perm B₂) : False := by
  have h₁ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₁) (j:=d₉)
    (A:=A₁ ++ []) (B:=d₂ :: d₃ :: d₄ :: d₅ :: d₆ :: d₇ :: A₂ ++ d₈ :: []) (C:=d₁₀ :: P)
    (D:=B₁ ++ d₇ :: d₆ :: d₅ :: d₄ :: d₃ :: d₂ :: []) (E:=B₂ ++ d₁₀ :: []) (F:=d₈ :: Q)
    (by simpa using h₀)
  have h₂ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₅) (j:=d₈)
    (A:=d₂ :: d₃ :: d₄ :: []) (B:=d₆ :: d₇ :: A₂ ++ []) (C:=d₉ :: A₁ ++ d₁ :: d₁₀ :: P)
    (D:=B₂ ++ d₁₀ :: d₉ :: B₁ ++ d₇ :: d₆ :: []) (E:=d₄ :: d₃ :: d₂ :: d₁ :: []) (F:=Q)
    (by simpa using h₁)
  have h₃ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₃) (j:=d₁₀)
    (A:=d₆ :: d₇ :: A₂ ++ d₈ :: d₂ :: []) (B:=d₄ :: d₅ :: d₉ :: A₁ ++ d₁ :: []) (C:=P)
    (D:=d₄ :: []) (E:=d₂ :: d₁ :: d₈ :: B₂ ++ []) (F:=d₉ :: B₁ ++ d₇ :: d₆ :: d₅ :: Q)
    (by simpa using h₂)
  have h₄ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₁) (j:=d₆)
    (A:=d₄ :: d₅ :: d₉ :: A₁ ++ []) (B:=d₁₀ :: []) (C:=d₇ :: A₂ ++ d₈ :: d₂ :: d₃ :: P)
    (D:=d₂ :: []) (E:=d₈ :: B₂ ++ d₁₀ :: d₄ :: d₃ :: d₉ :: B₁ ++ d₇ :: []) (F:=d₅ :: Q)
    (by simpa using h₃)
  have h₅ := Realm.switch (r:=r) (a:=a) (b:=b) (i:=d₇) (j:=d₂)
    (A:=d₁₀ :: d₆ :: d₄ :: d₅ :: d₉ :: A₁ ++ d₁ :: []) (B:=A₂ ++ d₈ :: []) (C:=d₃ :: P)
    (D:=d₈ :: B₂ ++ d₁₀ :: d₄ :: d₃ :: d₉ :: B₁ ++ []) (E:=d₆ :: []) (F:=d₁ :: d₅ :: Q)
    (by simpa using h₄)
  refine unit_test (a:=a) (b:=b) (i:=d₄)
    (A:=A₂ ++ d₈ :: d₂ :: d₁₀ :: d₆ :: []) (B:=d₆ :: d₂ :: d₈ :: B₂ ++ d₁₀ :: [])
    (C:=d₅ :: d₉ :: A₁ ++ d₁ :: d₇ :: d₃ :: P) (D:=d₃ :: d₉ :: B₁ ++ d₇ :: d₁ :: d₅ :: Q)
    hs (by simpa using h₅) ?_
  intro j
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,he₂.mem_iff]

  tauto

end Coil
end Hinge
end Prism
end PMix.Fixed
