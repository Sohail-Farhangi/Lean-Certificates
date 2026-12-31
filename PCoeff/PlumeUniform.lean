module

public import PCoeff.PlumeOutside
public import PCoeff.PlumeGate
public import PCoeff.PlumeInner

/-! # Uniform dyadic decay for all admissible boxes -/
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

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

namespace Plume
open Cavity
variable {D : ProbeSpace k}

variable {f g : Fin k → ℕ} {N₀ : ℕ}

namespace Plan
variable (P : Plan k)

theorem bounded (hp : p.Valid) (ho : (interior (cone p)).Nonempty)
    (ht : 0 < t) (hu : t ≤ 1) (hn : P.fits f g N₀) (hg : g P.pivot = 0) :
    volume (P.panel p t f g) ≤ ENNReal.ofReal ((256:ℝ)^k*(1/2:ℝ)^N₀) := by
  obtain ⟨hw,hw',hj,hj',hf,hc,rfl|⟨l,hl⟩⟩ := hn
  · exact P.initial p t f g
  rcases lt_max_iff.mp hl with hh|hh
  · obtain ⟨a,b,ha,hb,he⟩ := reach_gap hp ho hh hw
    rcases he with he|he
    · exact P.gate ht hu hp.1 (fun i ↦ (hp.2.2 i).1) (hf _ P.mem) hb (hc a ha)
        he (fun _ hz ↦ (hz.2.2 a ha).1)
    exact P.gate ht hu hp.2.1 (fun i ↦ (hp.2.2 i).2) (hf _ P.mem) hb (hc a ha)
      he (fun _ hz ↦ (hz.2.2 a ha).2)
  have hk : 1 ≤ k := Nat.zero_lt_of_lt l.isLt
  have hh' := (Nat.le_mul_of_pos_left N₀ hk).trans_lt hh
  have h₁ : f l = 0 := Nat.eq_zero_of_not_pos fun h ↦ by have := hc l h; omega
  by_cases H : l ∈ P.rare
  · exact P.inner p t H h₁ hg hh'.le
  have h₂ : l ∈ P.rest := by
    rw [rest,Finset.mem_sdiff,P.outer_at]
    exact ⟨⟨by rintro rfl; omega,by rintro rfl; omega⟩,H⟩
  exact P.outside p t h₂ h₁ hw hw' hh'.le

end Plan

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
