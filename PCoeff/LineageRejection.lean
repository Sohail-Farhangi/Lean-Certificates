module

public import PCoeff.LineageFirm
public import PCoeff.LineageExits
public import PMix.PhasePower
public import PMix.PhaseTorsion
public import PMix.PhaseReject
public import PMix.PhaseNotTorsion

/-! # Off-diagonal components exclude transfers for recurrent nontorsion laws -/
@[expose] public section
noncomputable section

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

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

theorem phase_power (ht : P.Transport A ν)
    (h : A.Firm (P.pt 0) (ν 0)) (hn : ¬ (∀ᵐ q ∂ν 0, q.1 = q.2)) :
    ∃ d > 0, ∀ z : ℕ → Book (n+2), P.Tracks z →
      Good (ν 0) ((P.rows A 0).voice (z 0)) d →
      (∃ᶠ j in atTop, Good (ν j) ((P.rows A j).voice (z j)) d) →
      ∃ k : ℕ, 0 < k ∧ Coboundary (P.rows A 0).area (P.rows A 0).V
        ((P.rows A 0).voice (z 0 ^ k)) := by
  let C := P.rows A 0
  have : IsProbabilityMeasure C.area := A.probability _
  have : IsProbabilityMeasure (ν 0) := h.1.prob
  have hs : Separated C.area (ν 0) := h.separated A hn
  have he : ErgodicLaw (action C.V) C.area := by
    change ErgodicLaw _ (A.Frame (P.pt 0)).area
    rw [← h.1.first]
    exact push_ergodic (V:=action C.V.together) measurable_fst h.1.erg
      (fun t ↦ ⟨t,.of_forall fun _ ↦ rfl⟩)
  obtain ⟨d,hd,hg⟩ := hs.power (T:=C.V) C.v_area h.1.vert h.1.erg
  refine ⟨d,hd,?_⟩
  intro z hz h₀ hr
  have hf : ∃ᶠ j in atTop, Good (ν 0) (P.voices A z j) d :=
    hr.mono fun j hj ↦ (P.from_start A j).rewind_good _ _ (P.initial A ht j) (hz.1 j) hj
  obtain ⟨k,hk,hp⟩ := hg (P.rescaling A hz) h₀ hf
  have hpow : C.Sings (z 0 ^ k) := by
    refine ⟨(hz.1 0).pow k,fun a b hab ↦ ?_⟩
    simp only [Pi.pow_apply,(P.sings A hz 0).respects a b hab]
  exact ⟨k,hk,(C.voiced hpow).coboundary C.v_area he hp⟩

end Path
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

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
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)
open PMix.Isolation


open PMix.Twist PMix.Sectors
variable {z : ℕ → Book (n+2)}


variable {ν : P.Law A} {π : Measure (Book (n+2))}

def Revisits (ν : P.Law A) (x : Book (n+2)) :=
  ∃ z : ℕ → Book (n+2), z 0 = x ∧ P.Tracks z ∧ MapClusterPt x atTop z ∧
    ∀ m : ℕ, Good (ν 0) ((P.rows A 0).voice x) (1/((m:ℝ)+1)) →
      ∃ᶠ j in atTop, Good (ν j) ((P.rows A j).voice (z j)) (1/((m:ℝ)+1))

theorem phase_reject (ht : P.Transport A ν) (h : A.Firm (P.pt 0) (ν 0))
    (hn : ¬ (∀ᵐ q ∂ν 0, q.1 = q.2)) (hu : ∀ᵐ x ∂π, Tuned x)
    (hh : ∀ᵐ x ∂π, ∀ᵐ y ∂π, ¬ Torsion (quotient x y))
    (hr : ∀ᵐ x ∂π, ∀ᵐ y ∂π, P.Revisits A ν (quotient x y)) :
    (P.rows A 0).Rejects (ν 0) π := by
  obtain ⟨d,hd,hg⟩ := P.phase_torsion A ht h hn
  let r (j : ℕ) := 1/((j:ℝ)+1)
  have hl : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨m,hm⟩ := (hl.eventually (gt_mem_nhds hd)).exists
  have : IsProbabilityMeasure (ν 0) := h.1.prob
  refine (P.rows A 0).rejects_of_gap h.1.vert h.1.erg hu
    (show 0 < r m by unfold r; positivity) ?_
  filter_upwards [hh,hr] with x hx hr'
  filter_upwards [hx,hr'] with y hy hr''
  obtain ⟨z,he,hz,hc,hf⟩ := hr''
  intro ha
  apply hy
  rw [← he] at hc ⊢
  have hb := hf m ha
  rw [← he] at ha
  exact hg z hz (fun s ↦ (ha s).trans (le_of_lt hm))
    (hb.mono fun j hj s ↦ (hj s).trans (le_of_lt hm)) hc

end Path
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

open PMix.Twist PMix.Sectors PMix.Isolation


open scoped Classical ComplexConjugate

variable {π : Measure (Book (n+2))}

theorem exit_nontorsion (he : ExitNull π) (hu : ∀ᵐ z ∂π, Tuned z) :
    ∀ᵐ z ∂π, ∀ᵐ w ∂π, ¬ Path.Torsion (quotient z w) := by
  filter_upwards [hu] with z hz
  have ha (a : Fin (n+2) → ℂ) : ∀ᵐ w ∂π, exits w ≠ a :=
    ae_iff.mpr (by simpa using he a)
  let F (k : ℕ) := Polynomial.nthRootsFinset k (1:ℂ)
  have h (k : ℕ) : ∀ᵐ w ∂π, ∀ r : Fin (n+2) → ↥(F k),
      exits w ≠ (fun i ↦ conj ((r i).val / exits z i)) :=
    ae_all_iff.mpr fun _ ↦ ha _
  filter_upwards [ae_all_iff.mpr h] with w hw
  rintro ⟨k,hk,h'⟩
  let r (i : Fin (n+2)) : ↥(F k) :=
    ⟨exits (quotient z w) i,(Polynomial.mem_nthRootsFinset hk 1).mpr (h' i)⟩
  apply hw k r
  funext i
  have hn : exits z i ≠ 0 := by
    intro ho
    have h₁ : ‖exits z i‖ = 1 := hz.unit _
    simp [ho] at h₁
  change exits w i = conj (exits z i * conj (exits w i) / exits z i)
  rw [mul_div_cancel_left₀ _ hn,starRingEnd_self_apply]

end PMix.Lineage.Atlas
end
