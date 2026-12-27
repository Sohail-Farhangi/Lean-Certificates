module
public import Revision.Counter
public import Revision.Lift
public import Revision.Retract

/-! The same source, counter, and spherical observation on the skew product. -/
@[expose] public section
noncomputable section
namespace Katznelson.Drive
open Finset
open scoped Tower.Chain
open Set TopologicalSpace Filter Topology
variable {G : Type} [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
variable [TwoSided G]
namespace Scheme
variable (C : Scheme G)

theorem observation {V : G → Vec} (hv : Continuous V)
    (hunit : ∀ x, UnitVec (V x))
    (hflip : ∀ x j, |V (C.D.c*x) j + V x j| ≤ 1/32)
    (hmod : ∀ x y : G, dist x y ≤ C.e 0 → ∀ j, |V x j - V y j| ≤ 1/32) :
    Nonempty (Reversal C.system C.chosen) := by
  refine ⟨⟨fun p => V p.2,C.label,hv.comp continuous_snd,C.label_cont,
    fun _ => hunit _,C.cycles,fun r hr _ => C.fixed r hr,?_,?_⟩⟩
  · intro p i j
    have h := hmod p.2 (C.limit i.val p.1 * p.2) (by
      have he := C.short i p.1
      rw [← TwoSided.r p.2 (C.limit i.val p.1) 1, one_mul,dist_comm] at he
      exact he) j
    exact h.trans (by norm_num)
  intro r hr _ p j
  have he := C.target hr p.1
  have h := hmod (C.limit r p.1 * p.2) (C.D.c * p.2) (by rwa [TwoSided.r]) j
  change |V (C.limit r p.1 * p.2) j - -V p.2 j| ≤ _
  rw [abs_le] at h ⊢
  have hf := abs_le.mp (hflip p.2 j)
  constructor <;> linarith

end Scheme

open CentralShift
open scoped Matrix.Norms.L2Operator

scoped instance measSU {q : ℕ} : MeasurableSpace (SU q) := borel _
scoped instance borelSU {q : ℕ} : BorelSpace (SU q) := ⟨rfl⟩

theorem reversal_exists :
    ∃ p : ℕ, ∃ _ : NeZero p, 2 ≤ p ∧ ∃ C : Scheme (Twin p), Nonempty (Reversal C.system C.chosen) := by
  obtain ⟨p,hp,hp',_,hc,V,hV,hu,he⟩ := lemma11_1 (show (0:ℝ) < 1/32 by norm_num)
  obtain ⟨ψ,hψ,hs⟩ := lift_pivot p
  let D : Source (Twin p) := ⟨pivot p,hc,p*(p+1),by nlinarith,ψ,hψ,hs⟩
  obtain ⟨δ,hd,hm⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hV) (1/32) (by norm_num)
  obtain ⟨C,hD,hδ⟩ := build D hd
  refine ⟨p,hp,hp',C,C.observation hV hu ?_ ?_⟩
  · intro x i
    rw [hD]
    change |V (pivot p * x) i + V x i| ≤ _
    have hh := (single_le_sum (s:=univ) (f:=fun j => (V (pivot p * x) j + V x j)^2)
      (fun j _ => sq_nonneg _) (mem_univ i)).trans (he x)
    exact le_of_sq_le_sq (by rw [sq_abs]; exact hh.trans (by norm_num)) (by norm_num)
  intro x y h j
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist _ _ _).trans (hm (h.trans_lt hδ)).le

end Katznelson.Drive
end
