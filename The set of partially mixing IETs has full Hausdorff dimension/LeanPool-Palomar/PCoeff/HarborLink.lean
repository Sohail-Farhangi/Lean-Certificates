module

public import PCoeff.HarborScale

/-! # Every branch must participate in a thin meeting -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
namespace Peak.Channeled
open PMix.Rauzy Return Defect Suspend Fabric
open scoped Matrix
variable {C : Channeled π} {x z : Fin k → ℝ} {s t : ℝ}

namespace Spot
variable {X Y : Spot C} {H : Block C.row C.L C.R 1}


open PMix.SectionMap

variable {f : Fin k → ℝ}


open PMix.Fixed.Clock Edge Traverse RankBand.Harbor
variable {a : ℝ} {p : Rows (Fin k)} {M : List (Arrow (Fin k))}


open Prism.Hinge.Strand PMix.Window

def tariff (C : Channeled π) (M : List (Arrow (Fin k))) :=
  max (Speed.length C.L) (2^M.length * toll C)

def Linked (p : Rows (Fin k)) (x : Fin k → ℝ) (n : ℕ) (d : ℝ) :=
  ∀ i, d ≤ x i ∧
    (Meeting (p.iet x) (frontPart p.top x i d) (near p x d) n ∨
      Meeting (p.iet x) (near p x d) (frontPart p.top x i d) n)

theorem linked (X : Spot C) (hp : p.Valid) (ht : Absolute p) (hs : Prism.Simple p)
    (hM : Walk p M C.row) (hu : Gently C u) (h : Above C.row X.w X.z f (1-u))
    (hi : Independent X.w) (ha : 0 < a) (hl : 8*(tariff C M * u) ≤ a)
    (hb : a ≤ |C.row.jump X.w ⬝ᵥ f| * (height C.row X.z ⬝ᵥ f)) :
    ∃ (n : ℕ) (d : ℝ), 0 < n ∧ 0 < d ∧ d * n = 8*(tariff C M * u) ∧
      (n:ℝ) = tick M ⬝ᵥ f ∧ a ≤ |C.row.jump X.w ⬝ᵥ f| * (n:ℝ) ∧
      Linked p (product ℝ M *ᵥ X.w) n d := by
  obtain ⟨n,hn,hn',hc,he⟩ := X.to_power hp ht hM hu h hb
  have hd := drift C.cut C.standard C.bent C.swept hu.1 X.front X.rear h
  obtain ⟨d,h₁,h₂,h₃,h₄⟩ := scale_le ha hc hl
    (hd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hu.1))
    (he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hu.1))
  have hw : Widths M (product ℝ M *ᵥ X.w) X.w :=
    hM.width_iff.mpr ⟨(slice_normal C.cut X.front).1,rfl⟩
  refine ⟨n,d,hn,h₁,h₃,hn',hc,fun i ↦ ?_⟩
  have h₅ := (h₂.trans (h.1 i)).trans (Edge.width_mono hw _)
  exact ⟨h₅,short_meeting hp hw.positive hs (preceding hM hi) h₁.le h₅ h₄⟩

end Spot
end Peak.Channeled
end PMix.Fixed
