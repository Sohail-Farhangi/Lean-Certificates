module

public import IET.LocalFibre

/-! # Finite polynomial relations before taking rational spans

The truncation is simultaneous for all twists at the same base
point. We apply the boundary theorem in the full marked lattice,
then disintegrate. Polynomial uniqueness uses the actual clock law.
-/

@[expose] public section
noncomputable section
namespace IET.Chart.Dynamics.Mark

open IET.Clock IET.Boundary IET.Prefix IET.Hierarchy Filter MeasureTheory Set Mixing ProbabilityTheory
open IET.QuotientLine
open scoped Topology Classical Matrix

variable {T : ℝ → ℝ} {ι : Type} [Fintype ι] {σ : Measure Frequency}
  {m c : ℝ} {N k a t : ℕ} {M : Mark T ι σ m c N k a t}

local notation "Ω" => X T ι σ m c N
local notation "Y" => Phase (Lattice a)
local notation "H" => Phase (Lattice t)

local instance (k : ℕ) : Countable (Multiplicative (Lattice k)) :=
  Multiplicative.ofAdd.surjective.countable

namespace Pairing

variable [Fact (0 < c)] {μ : Measure (X T ι σ m c N)} {L : ℝ}
variable (P : M.Pairing μ L)

local notation "Λ" => Clock.uniform (Lattice t)


set_option maxHeartbeats 700000 in
theorem boundary [MeasurableSpace Circle] (hL : 0 ≤ L) (x : Ω) (hx : M.Ready x)
    (hf : ∀ᵐ z ∂(M.kernel x).restrict (P.event x),
      GoodFibre M.E.π (M.clock x) L (forwardLimit (M.gains x) (words x) (weights x)) Λ
        (twist (M.θ z)) (fun χ => P.J x (z,χ))) :
    ∃ (B : Matrix ι ι (Polys k)) (q : Polys k), q ≠ 0 ∧
      ∀ᵐ y ∂P.κ x, (B.map (M.eval y) * P.J x y).trace = M.eval y q := by
  have hg (i : ι) : 0 < M.clock x (M.E.π (M.gains x i)) := by
    rw [M.clock_gain x (hx 0)]
    exact (state x).minimal.pos _
  have hr : Function.Injective (M.clock x) :=
    (show (M.frame x).Valid _ _ from hx 0).injective
  obtain ⟨C,hC,_,_,hK,_⟩ := (depth_widths x).forward_data _ _ _ hg
  let K := forwardLimit (M.gains x) (words x) (weights x)
  obtain ⟨B,q,hB,hq,hn,h⟩ := matrix_boundary M.E.π (M.clock x) hr K L C hL hC hK
  refine ⟨polyMat hB.toFinset B,poly hq.toFinset q,poly_ne_zero q hq hn,?_⟩
  let w (z : Y) := twist (M.θ z)
  have hw (v : Lattice k) : Measurable (fun z => w z v) :=
    (wave v).continuous.measurable.comp (pull_measurable _)
  let D (z : Y) (χ : H) := P.J x (z,χ)
  have hJ (i j : ι) : Measurable (fun p : Y × H => D p.1 p.2 i j) :=
    (P.measurable_J i j).comp measurable_prodMk_left
  have ht : ∀ᵐ p ∂((M.kernel x).restrict (P.event x)).prod Λ,
      (laurent M.E.π (w p.1) B p.2 * D p.1 p.2).trace = laurent M.E.π (w p.1) q p.2 := by
    apply (Measure.ae_prod_iff_ae_ae (trace_measurable M.E.π w hw D hJ B hB q hq)).mpr
    filter_upwards [hf] with z hz
    exact h Λ (w z) (D z) hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  rw [P.κ_apply]
  filter_upwards [ht] with y hy
  let z := coords (AddEquiv.refl _) (assemble M.E.e y)
  change ((polyMat hB.toFinset B).map (evaluation z) * D y.1 y.2).trace =
    evaluation z (poly hq.toFinset q)
  rw [eval_laurent_matrix M.E.π _ _ z (M.eval_split y) B hB,
    eval_laurent M.E.π _ _ z (M.eval_split y) q hq]
  exact hy

variable [MeasurableSpace Circle] [BorelSpace Circle] [IsProbabilityMeasure σ]

def sourceLaw (hd : Rajchman σ) (x : Ω) (hx : M.Ready x) (hpos : 0 < P.κ x univ) :
    Law (Polys k) (Y × H) where
  good := ae (P.κ x)
  nonempty := by
    let _ : NeZero (P.κ x) := ⟨fun hz => hpos.ne' (by rw [hz]; rfl)⟩
    infer_instance
  ev := M.eval
  regular q hq := by
    have hv : (M.frame x).Valid (law x) (periods x) := hx 0
    have W := (witness hd x).some
    apply (ae_mono (P.κ_le x))
    exact (hv.assemble_preserving W).quasiMeasurePreserving.ae (hv.polynomial W hq)

set_option maxHeartbeats 700000 in
theorem witnesses [IsProbabilityMeasure μ] (hd : Rajchman σ) (hL : 0 ≤ L)
    (hr : ∀ᵐ x ∂μ, M.Ready x) (hb : ∀ x : Ω, Tendsto (dilation x) atTop atTop) :
    ∀ᵐ x ∂μ, ∃ s : Law (Polys k) (Y × H), s.good = ae (P.κ x) ∧ s.ev = M.eval ∧
      Nonempty (Slide.Witness s (P.J x)) := by
  filter_upwards [hr,P.κ_pos,P.fibres hr hb] with x hx hpos hf
  let s := P.sourceLaw hd x hx hpos
  obtain ⟨B,q,hq,he⟩ := P.boundary hL x hx hf
  obtain ⟨C,hC⟩ := s.has_frame B q hq (P.J x) he
  exact ⟨s,rfl,rfl,⟨⟨C,hC⟩⟩⟩

end Pairing
end IET.Chart.Dynamics.Mark
end
