module

public import PCoeff.LineagePath
public import PCoeff.FabricRecurrent
public import PMix.HistoryDiagonal
public import PMix.HistoryStationary

/-! # Recurrent pair laws in actual marked histories -/
@[expose] public section
noncomputable section

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip PMix.Sectors PMix.Observation

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)


theorem diagonal {ν : P.Law A} (h : P.Transport A ν)
    [IsFiniteMeasure (ν 0)]
    (ha : (ν 0).map Prod.fst ≪ (P.rows A 0).area)
    (hb : (ν 0).map Prod.snd ≪ (P.rows A 0).area)
    (vp : ∀ b, MeasurePreserving ((P.rows A 0).V.together.move b) (ν 0) (ν 0))
    (he : (P.rows A 0).VErgodic (ν 0))
    {Y : Type*} [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    {j : ∀ t, (P.rows A t).Pair → Y} (hj : ∀ t, Measurable (j t))
    (h₀ : MeasurableEmbedding (j 0))
    (hr : Returns (fun t ↦ discrepancy (ν t) (P.rows A t).H.together (j t) 1))
    {Z : Set ℝ} (hz : Z.Countable)
    (hd : ∀ᵐ p ∂ν 0, (P.rows A 0).dy p ∈ Z) :
    ∀ᵐ p ∂ν 0, p.1 = p.2 := by
  let E (t : ℕ) := ((P.from_start A t).pairs (P.rows A 0) (P.rows A t)).symm
  let g (t : ℕ) := j t ∘ E t
  have hg (t) : Measurable (g t) := (hj _).comp (E t).measurable
  have hm : MeasurableEmbedding (g 0) := h₀.comp (E 0).measurableEmbedding
  have eq : (fun t ↦ discrepancy (ν 0) (P.rows A 0).H.together (g t) (P.scale t)) =
      (fun t ↦ discrepancy (ν t) (P.rows A t).H.together (j t) 1) :=
    funext fun t ↦ (P.from_start A t).observe _ _ (P.initial A h t) (hj t)
  rw [← eq] at hr
  exact (P.rows A 0).recurrent_diagonal
    A.nonflat (A.free _) (A.distinct _)
    ha hb vp he hg hm (P.tends A) rfl hr hz hd

end Path
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip PMix.Sectors PMix.Observation

namespace Admitted
variable (A : U.Admitted ω D δ)


variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ] {T : Ω → Ω}
    {g : Ω → U.states ω}
    {ν : ∀ x, Measure (A.Frame (g x)).Pair}


theorem stationary_offsets (h : MeasurePreserving T ρ ρ)
    (hl : ∀ᵐ x ∂ρ, U.Link (g x).val (g (T x)).val)
    (hm : ∀ᵐ x ∂ρ, MeasurePreserving
      (Route.pairMap (A.Frame (g x)) (A.Frame (g (T x))) (g x).val.2.1)
      (ν (T x)) (ν x))
    {Y : Type*} [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    {j : ∀ x, (A.Frame (g x)).Pair → Y}
    (hj : ∀ x, MeasurableEmbedding (j x))
    (ho : ∀ q I, Measurable fun x ↦
      discrepancy (ν x) (A.Frame (g x)).H.together (j x) 1 q I) :
    ∀ᵐ x ∂ρ, IsFiniteMeasure (ν x) →
      (ν x).map Prod.fst ≪ (A.Frame (g x)).area →
      (ν x).map Prod.snd ≪ (A.Frame (g x)).area →
      (∀ b, MeasurePreserving ((A.Frame (g x)).V.together.move b) (ν x) (ν x)) →
      (A.Frame (g x)).VErgodic (ν x) →
      ∀ Z : Set ℝ, Z.Countable → (∀ᵐ p ∂ν x, (A.Frame (g x)).dy p ∈ Z) →
      ∀ᵐ p ∂ν x, p.1 = p.2 := by
  have allSteps : ∀ᵐ x ∂ρ, ∀ i, U.Link (g (T^[i] x)).val (g (T (T^[i] x))).val ∧
      MeasurePreserving (Route.pairMap (A.Frame (g (T^[i] x)))
        (A.Frame (g (T (T^[i] x)))) (g (T^[i] x)).val.2.1)
        (ν (T (T^[i] x))) (ν (T^[i] x)) :=
    ae_all_iff.mpr fun i ↦ (h.iterate i).quasiMeasurePreserving.ae (hl.and hm)
  have hr := returns_ae (f := fun x ↦
    discrepancy (ν x) (A.Frame (g x)).H.together (j x) 1) h ho
  filter_upwards [allSteps,hr] with x hx hs
  intro hf ha hb vp he Z hz hd
  let P : U.Path ω := ⟨fun i ↦ g (T^[i] x),fun i ↦ by
    rw [Function.iterate_succ_apply']
    exact (hx i).1⟩
  let M : P.Law A := fun i ↦ ν (T^[i] x)
  have ht : P.Transport A M := by
    intro i
    let Q (y : Ω) := MeasurePreserving (Route.pairMap (A.Frame (g (T^[i] x)))
      (A.Frame (g y)) (g (T^[i] x)).val.2.1) (ν y) (ν (T^[i] x))
    change Q (T^[i+1] x)
    rw [Function.iterate_succ_apply']
    exact (hx i).2
  have : IsFiniteMeasure (M 0) := hf
  exact P.diagonal A ht ha hb vp he (j := fun i ↦ j (T^[i] x))
    (fun i ↦ (hj _).measurable) (hj x) hs hz hd

end Admitted
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
namespace Admitted
variable (A : U.Admitted ω D δ)

include A

theorem bounds (u : U.states ω) : u.val ∈ U.box δ D.B :=
  (U.box_compact δ D.B).isClosed.mem_of_mapClusterPt
    (show MapClusterPt u.val atTop (U.cell ω) from u.property)
    (Eventually.of_forall (U.in_box ω A.reg))

theorem lower_roof (u : U.states ω) (i : Fin (n+2)) : δ ≤ u.val.1.2 i := by
  have h : MapClusterPt u.val atTop (U.cell ω) := u.property
  exact (isClosed_le continuous_const (show Continuous (fun z : U.Cell ↦ z.1.2 i)
    by fun_prop)).mem_of_mapClusterPt h (Eventually.of_forall fun b ↦ by
      change δ ≤ (U.scaleAt ω b)⁻¹ * U.roofAt ω b i
      rw [le_inv_mul_iff₀ (show 0 < U.scaleAt ω b from (A.reg.at_height b).pos),mul_comm _ δ]
      exact (A.reg.at_height b).spread i)

omit A in
theorem entry (U : Atlas n) (t : Fin U.m) (i j : Fin (n+2)) :
    0 < product ℝ (U.path [t]) i j := by
  rw [U.path_matrix,show multiply U.mat [t] = U.mat t by simp [multiply]]
  exact U.mat_positive _ i j

theorem common (u : U.states ω) (i : Fin (n+2)) :
    D.B⁻¹ * δ ≤ u.val.2.1 * u.val.1.2 i :=
  mul_le_mul (A.bounds u).2.1.1 (A.lower_roof u i) A.reg.rich.pos.le (A.ratio u).1.le

end Admitted
end PMix.Lineage.Atlas
end
