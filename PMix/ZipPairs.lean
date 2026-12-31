module

public import PMix.ObservationDiagonal
public import PMix.ZipCompose

/-! # Transporting a joining and its horizontal tests -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}


variable {J : Subfield ℝ} {f : J} {T : Board f n} {c : ℝ}

open MeasureTheory PMix.Observation
namespace Return
variable (C : B.Rows) (D : T.Rows)


variable (F : Return B T c)
include F

def pairMap (C : B.Rows) (D : T.Rows) (c : ℝ) : D.Pair → C.Pair :=
  Prod.map (unwrap C D c) (unwrap C D c)

def invert (C : B.Rows) (D : T.Rows) (F : Return B T c) : D.Points ≃ᵐ C.Points :=
  let E := Equiv.ofBijective (unwrap C D c) ⟨F.inj C D,F.onto C D⟩
  have := D.std
  have := C.std
  ⟨E,borel C D c,inverse_meas E (borel C D c)⟩

def pairs (C : B.Rows) (D : T.Rows) (F : Return B T c) : D.Pair ≃ᵐ C.Pair :=
  MeasurableEquiv.prodCongr (F.invert C D) (F.invert C D)

theorem pair_emb : MeasurableEmbedding (pairMap C D c) :=
  (F.pairs C D).measurableEmbedding

end Return
end PMix.Zip
