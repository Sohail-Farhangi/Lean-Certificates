module
public import Katznelson.Vertical

@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Function Multiplicative NilBohr NilBohr.NilSystems NilBohr.NilSystems.Components NilBohr.Alweiss

open scoped Topology Manifold ContDiff
open TopologicalSpace

theorem metric_exists (M : Nilrotation) : MetrizableSpace (M.G ⧸ M.Γ) := by
  let : IsTopologicalGroup M.G := topologicalGroup_of_lieGroup 𝓘(ℝ, M.E) ∞
  have : IsClosed (M.Γ : Set M.G) := Subgroup.isClosed_of_discreteTopology
  infer_instance

def dst (M : Nilrotation) : (M.G ⧸ M.Γ) → (M.G ⧸ M.Γ) → ℝ := by
  let := metric_exists M
  let := metrizableSpaceMetric (M.G ⧸ M.Γ)
  exact dist

def origin (M : Nilrotation) : M.G ⧸ M.Γ := (↑(1 : M.G))

def ball (M : Nilrotation) (r : ℝ) : Set (M.G ⧸ M.Γ) := {y | dst M y (origin M) < r}

theorem balls (M : Nilrotation) {r : ℝ} (hr : 0 < r) :
    IsOpen (ball M r) ∧ origin M ∈ ball M r := by
  let := metric_exists M
  let := metrizableSpaceMetric (M.G ⧸ M.Γ)
  exact ⟨Metric.isOpen_ball,Metric.mem_ball_self hr⟩

theorem small_ball {M : Nilrotation} {U : Set (M.G ⧸ M.Γ)}
    (hu : IsOpen U) (h : origin M ∈ U) :
    ∃ n : ℕ, ball M (1/((n:ℝ)+1)) ⊆ U := by
  let := metric_exists M
  let := metrizableSpaceMetric (M.G ⧸ M.Γ)
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds h)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  exact ⟨n,(Metric.ball_subset_ball hn.le).trans hb⟩

/-- An item of the catalogue. We fix a compatible metric on each
nilmanifold; the conclusion can use any open target containing the origin. -/
structure Test where
  M : Nilrotation
  q : ℕ
  pos : 0 < q
  K : Type
  [top : TopologicalSpace K]
  [cpt : CompactSpace K]
  [ne : Nonempty K]
  a : K → M.G
  cont : Continuous a
  η : ℝ
  radius : 0 < η

attribute [instance] Test.top Test.cpt Test.ne

namespace Test
variable (A : Test)

def hit (x : A.K) (t : ℕ) : Prop :=
  (↑((A.a x)^t) : A.M.G ⧸ A.M.Γ) ∈ ball A.M A.η

def times (x : A.K) := {r : ℕ | ∃ t : ℕ, 0 < t ∧ A.hit x t ∧ A.q * t = r}

theorem open_hit (t : ℕ) : IsOpen {x : A.K | A.hit x t} := by
  let : IsTopologicalGroup A.M.G := topologicalGroup_of_lieGroup 𝓘(ℝ, A.M.E) ∞
  exact (balls A.M A.radius).1.preimage
    (QuotientGroup.continuous_mk.comp (A.cont.pow t))

end Test

end Katznelson.Flag
end
