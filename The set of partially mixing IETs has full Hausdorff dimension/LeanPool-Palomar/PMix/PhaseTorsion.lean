module

public import PMix.TileExits
public import PMix.PhasePower

/-! # Recurrent agreement on a nondiagonal firm law forces torsion -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)
open PMix.Isolation


open PMix.Twist PMix.Sectors
variable {z : ℕ → Book (n+2)}


variable {ν : P.Law A}

def Torsion (z : Book (n+2)) :=
  ∃ k : ℕ, 0 < k ∧ ∀ i, z (Pi.single i 1) ^ k = 1

theorem phase_torsion (ht : P.Transport A ν)
    (h : A.Firm (P.pt 0) (ν 0)) (hn : ¬ (∀ᵐ q ∂ν 0, q.1 = q.2)) :
    ∃ d > 0, ∀ z : ℕ → Book (n+2), P.Tracks z →
      Good (ν 0) ((P.rows A 0).voice (z 0)) d →
      (∃ᶠ j in atTop, Good (ν j) ((P.rows A j).voice (z j)) d) →
      MapClusterPt (z 0) atTop z → Torsion (z 0) := by
  obtain ⟨d,hd,hp⟩ := P.phase_power A ht h hn
  refine ⟨d,hd,?_⟩
  intro z hz hg hf hc
  obtain ⟨k,hk,hh⟩ := hp z hz hg hf
  refine ⟨k,hk,?_⟩
  intro i
  have hz' : P.Tracks (fun j ↦ z j ^ k) :=
    ⟨fun j ↦ (hz.1 j).pow k,fun j ↦ (hz.2 j).pow k⟩
  obtain ⟨b,hb,hl⟩ := hc.tendsto_subseq
  have hu := (P.coboundary_exits A hz' hh i).comp hb.tendsto_atTop
  exact tendsto_nhds_unique ((tendsto_pi_nhds.mp hl (Pi.single i 1)).pow k) hu

end Path
end PMix.Reversal.Atlas
