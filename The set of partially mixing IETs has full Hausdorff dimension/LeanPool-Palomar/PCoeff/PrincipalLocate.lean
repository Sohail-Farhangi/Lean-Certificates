module

public import PCoeff.PrincipalProfile
public import PCoeff.PrincipalSeparated

/-! # Every non-negligible full-rank terminal event admits a critical profile -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

open scoped Matrix
variable {f : Fin k → ℝ} {hm : Measurable (Function.uncurry P)}
  {Z : Floor W p x z d P} {q : X} {r : ℝ} {w : List (Fin k)}


variable {r₀ : Rows (Fin k)} {e₀ : Arrow (Fin k)} {A : Set X} {G F : Set ℝ}
  {a₀ b₀ z₀ : Fin k → ℝ} {j₀ i₀ : Fin k} {s₀ : ℝ}

namespace Riding

open Prism.Hinge.Strand PMix.Sectors
variable {H : Motion X} {B C : List (Fin k)} {o : Fin k}

open Prism.Hinge
variable {c : ℝ} {U V : List (Fin k)}

open Absolute.Frame PMix.Window
variable {n m₁ : Fin k}

omit [MeasurableEq X] [IsFiniteMeasure μ]

namespace Ports
open Prism
variable {l h : Fin k}

open Barrier
variable {ε : ℝ}

variable (T : Deal p x z i B C ε)

include T

open Plume

theorem Deal.locate (hk : 3 ≤ k) (ho : (interior (cone p)).Nonempty)
    (ht : 0 ≤ ∑ m, z m) (hn : C ≠ []) (hf : Solitary p)
    (hu : 0 < u) (he : ε = u * (height p z ⬝ᵥ x)) (hi : x i ∈ Ioc (1:ℝ) 2)
    (ha : height p z ⬝ᵥ x ≤ 1) (hb : height p z ⬝ᵥ x < 2*(height p z i * x i))
    (hd : 2*spanLen C x < x i) :
    (x,z) ∈ Cavity.compacted p i ((1+2*(4*slack k+1))*u) ∨
      ∃ Q : Plan k, Q.win = i ∧ Principal p x z i Q.main B C ε ∧
        Q.Profile p (slack k*u) x z := by
  by_cases hm : (x,z) ∈ Cavity.compacted p i ((1+2*(4*slack k+1))*u)
  · exact Or.inl hm
  obtain ⟨hl,hw⟩ := T.separated ht hn hf he hi.1 hu hm
  obtain ⟨j,hj,h₁,h₂,h₃⟩ := T.select hf hl
  have H : Principal p x z i j B C ε := ⟨T,hf,ht,hj,h₁,h₂,h₃⟩
  obtain ⟨Q,hq,hq',hp⟩ := H.profile hk ho hi hu he ha hb hd hw
  exact Or.inr ⟨Q,hq,hq'.symm ▸ H,hp⟩

end Ports

end Riding

end Defect

end PMix.Fixed
