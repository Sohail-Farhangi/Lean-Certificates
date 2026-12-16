module
public import Katznelson.SecondDifference

/-! Equicontinuity and differences of return times. The acting maps need not be isometries. -/
@[expose] public section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


variable {X : Type} [MetricSpace X] {T : System X}

theorem shrink_returns (he : Equicontinuous T.run) (x : X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ Diff {j : ℤ | dist (T j x) x < δ} ⊆
      {j : ℤ | dist (T j x) x < ε} := by
  obtain ⟨δ,hd,h⟩ := Metric.equicontinuousAt_iff.mp (he x) (ε/2) (half_pos hε)
  refine ⟨δ,hd,?_⟩
  rintro n ⟨a,ha,hb⟩
  have h₁ := h (T a x) ha (-a)
  have h₂ := h (T (a+n) x) hb (-a)
  rw [System.cancel] at h₁
  rw [← T.add,neg_add_cancel_left,dist_comm] at h₂
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add h₂ h₁).trans_eq (add_halves ε))


theorem neighborhoods [CompactSpace X] (hm : T.Minimal) (he : Equicontinuous T.run)
    (x : X) {U : Set X} (ho : IsOpen U) (hx : x ∈ U) :
    ∃ B : Box, B.region ⊆ {j : ℤ | T j x ∈ U} := by
  obtain ⟨ε,hε,h⟩ := Metric.isOpen_iff.mp ho x hx
  obtain ⟨δ,hd,hs⟩ := shrink_returns he x hε
  obtain ⟨η,he',hw⟩ := shrink_returns he x hd
  have ha := along_open T hm (V := Metric.ball x η) Metric.isOpen_ball (Metric.nonempty_ball.mpr he') x
  obtain ⟨B,hb⟩ := second_difference (positive_syndetic ha)
  refine ⟨B,fun j hj => ?_⟩
  obtain ⟨a,h₁,h₂⟩ := hb hj
  exact h (hs ⟨a,hw h₁,hw h₂⟩)

def equiTest (R : Set ℕ) : Prop :=
  ∀ {Z : Type} [MetricSpace Z] [CompactSpace Z] [Nonempty Z] (S : System Z),
    S.Minimal → Equicontinuous S.run → S.Recurrent R

/-- Section 2.1. The direction from Bohr recurrence uses the second
difference inclusion of Section 3, avoiding structural duality. -/
theorem equicontinuous_iff (R : Set ℕ) : Bohr R ↔ equiTest R := by
  constructor
  · intro h Z _ _ _ S hm he U ho hn
    obtain ⟨x,hx⟩ := hn
    obtain ⟨B,hB⟩ := neighborhoods hm he x ho hx
    obtain ⟨n,hn,hp,hits⟩ := h B.d B.pos B.ε B.rad B.α
    exact ⟨n,hn,hp,x,hx,hB (by intro j; simpa using hits j)⟩
  intro h
  apply Rotations.from_test
  intro d _ a
  have hc : CompactSpace (Rotations.carrier a) := Rotations.compact a
  apply h _ (Rotations.dense_minimal (Rotations.generates a))
  apply UniformEquicontinuous.equicontinuous
  refine Metric.uniformEquicontinuous_iff.mpr fun ε he => ⟨ε,he,?_⟩
  intro x y hxy n
  change dist (n • Rotations.generator a + x) (n • Rotations.generator a + y) < ε
  rw [dist_add_left]
  exact hxy

end Katznelson.Paper
end
