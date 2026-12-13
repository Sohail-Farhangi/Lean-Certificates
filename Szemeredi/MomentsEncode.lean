module
public import Szemeredi.MomentsStableProjected

@[expose] public section
noncomputable section
open MeasureTheory Filter Set MeasurableSpace TopologicalSpace
open scoped Topology Classical
namespace Szemeredi.Moments.Listing
open Szemeredi.Graph (Test Cell Face)


/-! ## A compact binary code with an explicit physical row -/

open Szemeredi.Graph.Bits (Code)
abbrev B (k : ℕ) := Code × Code × Code × ShiftSpace k

variable {X : Type} {d k : ℕ} [MeasurableSpace X] [CountablyGenerated X]

def encode (f : X → ShiftSpace k) (z : Record X) : B k :=
  (Szemeredi.Graph.Bits.encode z.1, Szemeredi.Graph.Bits.encode z.2.1,z.2.2,f z.2.1)

theorem encode_meas {f : X → ShiftSpace k} (hf : Measurable f) : Measurable (encode f) :=
  (Szemeredi.Graph.Bits.encode_meas.comp measurable_fst).prodMk
    ((Szemeredi.Graph.Bits.encode_meas.comp (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_snd).prodMk (hf.comp (measurable_fst.comp measurable_snd))))

def pack (f : Face d → X → ShiftSpace k) (z : Cell (Face d) (Record X)) (i : Face d) :=
  encode (f i) (z i)

theorem pack_meas {f : Face d → X → ShiftSpace k} (hf : ∀ i, Measurable (f i)) :
    Measurable (pack f) :=
  Measurable.of_eval fun i => (encode_meas (hf i)).comp (measurable_pi_apply i)

variable [StandardBorelSpace X] [Nonempty X]

def decode (z : B k) : Record X :=
  ((Szemeredi.Graph.Bits.decode_exists (T := X)).choose z.1,
    (Szemeredi.Graph.Bits.decode_exists (T := X)).choose z.2.1,z.2.2.1)

theorem decode_meas : Measurable (decode (k := k) (X := X)) := by
  have h := (Szemeredi.Graph.Bits.decode_exists (T := X)).choose_spec.1
  exact (h.comp measurable_fst).prodMk
    ((h.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))

theorem decode_encode (f : X → ShiftSpace k) (z : Record X) :
    decode (encode f z) = z := by
  have h := (Szemeredi.Graph.Bits.decode_exists (T := X)).choose_spec.2
  exact Prod.ext (h _) (Prod.ext (h _) rfl)

def unpackCodes (z : Cell (Face d) (B k)) (i : Face d) : Record X := decode (z i)

theorem unpackCodes_meas : Measurable (unpackCodes (k := k) (X := X) (d := d)) :=
  Measurable.of_eval fun i => decode_meas.comp (measurable_pi_apply i)

theorem unpackCodes_pack (f : Face d → X → ShiftSpace k) (z : Cell (Face d) (Record X)) :
    unpackCodes (pack f z) = z := funext fun i => decode_encode (f i) (z i)

end Szemeredi.Moments.Listing
