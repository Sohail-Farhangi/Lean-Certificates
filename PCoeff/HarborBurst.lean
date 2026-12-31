module

public import PCoeff.HarborLink
public import PCoeff.StrandApart

/-! # The short-connection constraint on large chart comparisons -/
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


open Radial

theorem burst_linked (C : Channeled π) (hs : Prism.Solitary C.row) (ha : 0 < a) :
    ∃ (p : Rows (Fin k)) (M : List (Arrow (Fin k))),
      p.Valid ∧ Absolute p ∧ Prism.Simple p ∧ Walk p M C.row ∧
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ᵐ y ∂pairedLaw C.row C.L C.R, y ∈ burst C u a →
        ∃ (n : ℕ) (d : ℝ) (s : ℝ), 0 < n ∧ 0 < d ∧ d * n = 8*(tariff C M * u) ∧
          a ≤ |s| * n ∧ |s| ≤ Speed.length C.L * u ∧
          volume.real (errorSet p (product ℝ M *ᵥ y.1) n s) ≤ tariff C M * u ∧
          Linked p (product ℝ M *ᵥ y.1) n d := by
  obtain ⟨p,hp,ht,hr,⟨M,hM⟩,_⟩ := get_absolute C.standard
  refine ⟨p,M,hp,ht,hs p hr,hM,?_⟩
  have hl : Tendsto (fun u : ℝ ↦ 8*(tariff C M * u)) (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero] using (h₀.const_mul (tariff C M)).const_mul 8
  filter_upwards [gently C,hl.eventually (gt_mem_nhds ha)] with u hu hv
  filter_upwards [RankBand.law_independent C.cut] with y hi hy
  obtain ⟨hz,H,x,hx,he,f,hf,hb⟩ := hy
  have hw := (width_apply C.cut H hx).1
  rw [he] at hw
  let X : Spot C := ⟨y.1,y.2,hw,inlet_source hz⟩
  have hg : Above C.row X.w X.z f (1-u) := by
    change Above C.row y.1 y.2 f (1-u)
    rw [← he]
    exact hf.2
  obtain ⟨n,d,hn,hd,hd',hn',hs',hc⟩ := X.linked hp ht (hs p hr) hM hu hg hi ha hv.le hb
  obtain ⟨m,_,hm,_,hm'⟩ := X.to_power hp ht hM hu hg hb
  have hm₁ : m = n := by exact_mod_cast hm.trans hn'.symm
  subst m
  exact ⟨n,d,_,hn,hd,hd',hs',drift C.cut C.standard C.bent C.swept hu.1 X.front X.rear hg,
    hm'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hu.1),hc⟩

end Spot
end Peak.Channeled
end PMix.Fixed
