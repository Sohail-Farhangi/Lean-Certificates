module

public import PCoeff.GlowSpread
public import PCoeff.HazardDecay

/-! # Relative width control below the clearance threshold -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}

open Dusk
variable {D b₁ : ℝ}

open Plume
variable {P : Plan k} {η K : ℝ} {F : ℝ → Set (Joint k)}


namespace Glow
variable {N₀ : ℕ}


def Cushion (p : Rows (Fin k)) (l : List (Arrow (Fin k))) (x : Space k) (R K : ℝ) :=
  ∀ M N, l = M ++ N → ∀ q, Walk p M q → ∀ X, Widths M x X →
    ∀ b, 0 ≤ b → b*K ≤ R → ∀ i, X i ≤ b → ∀ j, X j ≤ b*K

theorem cushion (hp : p.Valid) (ho : (interior (cone p)).Nonempty)
    (hs : ClearStart p x w D δ t) (hr : Roomy p w N₀ u x)
    (hl : Speed.length l ≤ D) (hd : 0 ≤ δ) (hK : 1 ≤ K) (hk : k ≤ δ*K) :
    Cushion p l x (width u*x w) (K^k) := by
  intro M N he q h X hw b hb hB i hi
  obtain ⟨m,hm⟩ := hs.last
  apply spread hb hK hi
  intro a ha h₁ S hS h₂ h₃ j
  by_contra hj
  have hc : Uncrowded p x a := fun m n hy ↦
    (mul_le_mul_of_nonneg_left (h₁.trans hB) (Nat.cast_nonneg _)).trans_lt (hr.2.1 m n hy)
  have hM : Speed.length M ≤ D := (Speed.length_mono M N).trans (he ▸ hl)
  have hg : ∀ o ∉ S, k*a ≤ δ*X o := by
    intro o hm'
    have hh := mul_le_mul_of_nonneg_right hk ha
    rw [mul_assoc] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (h₃ o hm') hd)
  obtain ⟨r,hh,σ,i,j,hn⟩ := Dusk.forces h hp ho hm hc hw hM ha hd hS
    ((h₁.trans hB).trans_lt (hr.1 i)) hj h₂ hg
  exact hs.clear r hh σ i j hn

end Glow
end Gate
end Strand
end Hinge
end Prism
end PMix.Fixed
