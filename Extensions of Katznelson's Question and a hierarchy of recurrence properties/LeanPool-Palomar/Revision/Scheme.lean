module
public import Revision.Base
public import Revision.Block

/-! Nested periods. The cost of a stage is paid from a telescoping reserve. -/
@[expose] public section
noncomputable section
namespace Katznelson.Drive
open Finset
open scoped Tower.Chain
open Set TopologicalSpace Filter Topology
variable {G : Type} [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

structure Scheme (G : Type) [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] where
  D : Source G
  P : Periods
  e : ℕ → ℝ
  pos : ∀ n, 0 < e n
  dec : StrictAnti e
  small : Tendsto e atTop (𝓝 0)
  B : ∀ j, Block D.c (P.T j) j ((e j - e (j+1))/2)
  next : ∀ j, P.T (j+1) = (B j).period

theorem build [PathConnectedSpace G] (D : Source G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : Scheme G, C.D = D ∧ C.e 0 < δ := by
  let r (k : ℕ) := δ/2 * (1/2:ℝ)^k
  have hp (k : ℕ) : 0 < r k := by unfold r; positivity
  have hm : StrictAnti r := strictAnti_nat_of_succ_lt fun k => by
    have : r (k+1) = r k*(1/2) := by unfold r; rw [pow_succ,mul_assoc]
    rw [this]
    linarith [hp k]
  have hs : Tendsto r atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul (δ/2)
  let L (k : ℕ) (t : {t : ℕ // 0 < t}) := Classical.choice (block_exists D t.property k
    (half_pos (sub_pos.mpr (hm (Nat.lt_succ_self k)))))
  let t : ℕ → {t : ℕ // 0 < t} := Nat.rec ⟨4,by decide⟩ fun k n =>
    ⟨(L k n).period,n.property.trans (L k n).grows⟩
  let T (k : ℕ) := (t k).val
  have hg : StrictMono T := strictMono_nat_of_lt_succ fun k => (L k (t k)).grows
  have hn {i j : ℕ} (h : i ≤ j) : T i ∣ T j := by
    induction j,h using Nat.le_induction with
    | base => exact dvd_refl _
    | succ j _ ih => exact ih.trans (L j (t j)).divides
  let P : Periods := ⟨T,fun k => (t k).property,rfl,hg,hn⟩
  exact ⟨⟨D,P,r,hp,hm,hs,fun k => L k (t k),fun _ => rfl⟩,rfl,by simpa [r] using hδ⟩

namespace Scheme
variable (C : Scheme G)

def cost (k : ℕ) := (C.e k - C.e (k+1))/2

theorem cost_pos (k : ℕ) : 0 < C.cost k := half_pos (sub_pos.mpr (C.dec (Nat.lt_succ_self k)))
theorem cost_le (k : ℕ) : C.cost k ≤ C.e k := by unfold cost; linarith [C.pos k,C.pos (k+1)]

def chosen := ⋃ k, (C.B k).S

theorem away : 0 ∉ C.chosen := by
  intro h
  obtain ⟨k,hk⟩ := mem_iUnion.mp h
  exact (Nat.not_lt_zero _) ((C.B k).legal 0 hk).1

theorem divides (r : ℕ) (hr : r ∈ C.chosen) : 4 ∣ r := by
  obtain ⟨k,hk⟩ := mem_iUnion.mp hr
  rw [← C.P.start]
  exact (C.P.nested (Nat.zero_le k)).trans ((C.B k).legal r hk).2.1

open NilBohr NilBohr.Alweiss

theorem nil : NilBohrRecurrent C.chosen := by
  intro m hm Q ε hε
  let b := max m (Finset.univ.sup fun i => complexity (Q i))
  obtain ⟨k,hk,he⟩ := ((eventually_ge_atTop b).and (C.small.eventually
    (gt_mem_nhds hε))).exists
  have hmk := (le_max_left m _).trans hk
  have hv (i : Fin m) : complexity (Q i) ≤ k+1 :=
    (Finset.le_sup (f := fun j => complexity (Q j)) (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans (hk.trans (Nat.le_succ _)))
  obtain ⟨d,hd,ht⟩ := (C.B k).hits m hm (hmk.trans (Nat.le_succ _)) Q hv
  have hr : d ∈ C.chosen := mem_iUnion.mpr ⟨k,hd⟩
  exact ⟨d,Nat.pos_of_ne_zero (by rintro rfl; exact C.away hr),hr,
    fun i => (ht i).trans_le ((C.cost_le k).trans he.le)⟩

end Scheme

end Katznelson.Drive
end
