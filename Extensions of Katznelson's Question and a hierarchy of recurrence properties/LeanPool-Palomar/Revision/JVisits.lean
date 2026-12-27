module
public import Revision.JDense
public import Revision.Together
public import Mathlib.Topology.Baire.LocallyCompactRegular

/-! A relative version of the Baire obstruction: the stabilizer of a point cannot fill the separated quotient. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X}
  [hd : Fact (Drive.Distal T)] {L : Subgroup (E T)} [CompactSpace L]

theorem full_visits (y : X) (ht : ∀ x : shadow L,
    ∃ k : L, k.val.val y = y ∧ Touch x (project L k))
    {ε : ℝ} (he : 0 < ε) : Dense (together L y ε) := by
  let U := {p : E T | dist (p.val y) y < ε}
  have hu : IsOpen U := Metric.isOpen_ball.preimage ((continuous_apply y).comp (em T).continuous)
  have ho := (phi_open _ (hu.prod hu)).preimage
    (continuous_subtype_val (p := fun v => v ∈ shadow L))
  refine (touch_dense ho ?_).mono ?_
  · intro x
    obtain ⟨k,hk,hh⟩ := ht x
    refine ⟨_,?_,hh⟩
    have h1 : (1 : E T) ∈ U := by change dist y y < ε; rwa [dist_self]
    have h2 : k.val ∈ U := by change dist _ _ < ε; rwa [hk,dist_self]
    exact ⟨(1,k.val),⟨h1,h2⟩,by simp [φ,project]⟩
  rintro p ⟨⟨q,r⟩,⟨hq,hr⟩,h⟩
  have he' : q⁻¹*r = p.val := tag.injective h
  have hp : q*p.val ∈ U := by rwa [← he',mul_inv_cancel_left]
  obtain ⟨n,hn⟩ := (dense_step T).exists_mem_open
    (hu.inter (hu.preimage (right T p.val))) ⟨q,hq,hp⟩
  exact ⟨n,hn⟩

theorem full_collapse (y : X) (ht : ∀ x : shadow L,
    ∃ k : L, k.val.val y = y ∧ Touch x (project L k)) (p : L) : p.val.val y = y := by
  let r (k : ℕ) : ℝ := 1/(k+1:ℝ)
  have hm : Dense (⋂ k : ℕ, together L y (r k)) :=
    dense_iInter_of_isOpen_nat (fun _ => together_open _ _)
      (fun _ => full_visits y ht (by unfold r; positivity))
  have hc : Continuous fun p : L => p.val.val y :=
    (continuous_apply y).comp ((em T).continuous.comp continuous_subtype_val)
  refine closure_minimal (t := {q : L | q.val.val y = y}) ?_
    (isClosed_eq hc continuous_const) (hm p)
  intro q hq
  apply hd.out _ _ y
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt he
  obtain ⟨n,hn,hn'⟩ := Set.mem_iInter.mp hq k
  refine ⟨_,Set.mem_range_self n,?_⟩
  rw [dist_comm,Prod.dist_eq]
  exact max_lt (hn'.trans hk) (hn.trans hk)

end Katznelson.Hull
end
