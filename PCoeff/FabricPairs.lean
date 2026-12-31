module

public import PCoeff.FabricCompose

/-! # Transport of pair laws and discrepancy tests -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

variable {X : Type*} {P : ℝ → ℝ → X} {H : Motion X} {c h : ℝ}
  {l : List (Arrow (Fin k))} {q : Rows (Fin k)} {w : Fin k → ℝ}

open scoped Matrix
variable {B T U : Sheet k}


open PMix.Observation
namespace Route
variable (C D : Sheet k) (F : Turn C D c)
include F

def pairMap (C : Sheet k) (D : Sheet k) (c : ℝ) : D.Pair → C.Pair :=
  Prod.map (unwrap C D c) (unwrap C D c)

def invert (C : Sheet k) (D : Sheet k) (F : Turn C D c) : D.Points ≃ᵐ C.Points :=
  let E := Equiv.ofBijective (unwrap C D c) ⟨F.inj,F.onto⟩
  have := D.std
  have := C.std
  ⟨E,Route.measurable,inverse_meas E (Route.measurable)⟩

def pairs (C : Sheet k) (D : Sheet k) (F : Turn C D c) : D.Pair ≃ᵐ C.Pair :=
  MeasurableEquiv.prodCongr (F.invert C D) (F.invert C D)

theorem pair_emb : MeasurableEmbedding (pairMap C D c) :=
  (F.pairs C D).measurableEmbedding

theorem pair_time (t : ℝ) (p : D.Pair) :
    pairMap C D c (D.H.together.move t p) =
      C.H.together.move (c*t) (pairMap C D c p) :=
  Prod.ext (F.horizontal t p.1) (F.horizontal t p.2)

theorem observe {ν : Measure C.Pair} {σ : Measure D.Pair}
    (h : MeasurePreserving (pairMap C D c) σ ν)
    {Y : Type*} [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    {u : D.Pair → Y} (hu : Measurable u) :
    discrepancy ν C.H.together (u ∘ (F.pairs C D).symm) c =
      discrepancy σ D.H.together u 1 := by
  funext q I
  let S := u ⁻¹' test Y I
  let E := (F.pairs C D).symm
  have hS : MeasurableSet S := (test_meas I).preimage hu
  have hm := hS.preimage E.measurable
  have ht : Measurable (C.H.together.move (c*q)) :=
    (C.horizontal_meas _).prodMap (C.horizontal_meas _)
  have he (p : D.Pair) : E (pairMap C D c p) = p := (F.pairs C D).symm_apply_apply p
  have ha : pairMap C D c ⁻¹' (E ⁻¹' S) = S := by
    ext p
    rw [mem_preimage,mem_preimage,he]
  have hb : pairMap C D c ⁻¹' (C.H.together.move (c*q) ⁻¹' (E ⁻¹' S)) =
      D.H.together.move q ⁻¹' S := by
    ext p
    rw [mem_preimage,mem_preimage,mem_preimage,← F.pair_time C D,he]
    rfl
  rw [discrepancy,discrepancy,one_mul,preimage_comp,
    ← h.measureReal_preimage (hm.preimage ht).nullMeasurableSet,
    ← h.measureReal_preimage hm.nullMeasurableSet,hb,ha]


end Route

end Fabric

end PMix.Fixed
