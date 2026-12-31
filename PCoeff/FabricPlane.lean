module

public import PCoeff.FabricMeas
public import PMix.TileParts

/-! # Representing the suspension by its planar measure -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

namespace Sheet
variable (B : Sheet k)

theorem read_meas : Measurable B.read :=
  (B.mtop.comp measurable_subtype_coe.fst).subtype_coe.prodMk measurable_subtype_coe.snd

theorem read_inj : Function.Injective B.read := by
  intro p q hh
  have he : B.top p.val.1 = B.top q.val.1 := Subtype.ext (congrArg Prod.fst hh)
  exact Subtype.ext (Prod.ext (B.top.injective he) (congrArg (fun x : ℝ × ℝ ↦ x.2) hh))

theorem std : StandardBorelSpace B.Points := by
  have := strip_std B.w
  exact B.up_regular.strip.standardBorel

theorem embed : MeasurableEmbedding B.read := by
  have := B.std
  exact B.read_meas.measurableEmbedding B.read_inj

/-- Lebesgue area in the common planar coordinates, without renormalizing. -/
def area : Measure B.Points := volume.comap B.read

theorem area_apply (s : Set B.Points) : B.area s = volume (B.read '' s) :=
  B.embed.comap_apply volume s


theorem preserve {f : Equiv.Perm B.Points} (hf : Measurable f)
    {D : Set (ℝ × ℝ)} (hD : D.Countable)
    (hd : ∀ p, B.read (f p) - B.read p ∈ D) :
    MeasurePreserving f B.area B.area := by
  have := B.std
  refine ⟨hf,?_⟩
  ext s hs
  have h := volume_translate (hs.preimage hf) B.embed B.embed
    (hf.measurableEmbedding f.injective) hD (fun p _ ↦ hd p)
  rw [Set.image_preimage_eq _ f.surjective] at h
  rw [Measure.map_apply hf hs,B.area_apply,B.area_apply,h]


end Sheet

end Fabric

end PMix.Fixed
