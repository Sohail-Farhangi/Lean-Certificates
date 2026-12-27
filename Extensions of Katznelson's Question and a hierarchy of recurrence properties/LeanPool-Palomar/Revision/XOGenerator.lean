module
public import Revision.XORaw
public import Revision.XOAction
public import Revision.YTBase

/-! §1.5. Ordinary one-generator compact group skew covers, including cocycles specified only modulo null sets. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.One
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Reduction
variable {Z Y : Process}

/-- A skew cover for the generator over the specified base. -/
def GeneratorStep (q : Y.Y → Z.Y) : Prop :=
  ∃ (K : Type) (_ : MetricSpace K) (_ : CompactSpace K) (_ : Group K)
    (_ : IsTopologicalGroup K) (_ : MeasurableSpace K) (_ : BorelSpace K)
    (ν : Measure K) (_ : IsProbabilityMeasure ν) (_ : ν.IsMulLeftInvariant)
    (_ : ν.IsOpenPosMeasure) (a : Z.Y → K) (_ : AEMeasurable a Z.μ) (π : Z.Y × K → Y.Y),
    MeasurePreserving π (Z.μ.prod ν) Y.μ ∧ (∀ᵐ x ∂Z.μ.prod ν, q (π x) = x.1) ∧
      ∀ᵐ x ∂Z.μ.prod ν, π (Z.R 1 x.1, a x.1 * x.2) = Y.R 1 (π x)

theorem generator_iff (q : Y.Y → Z.Y) :
    GeneratorStep (Z:=Z) (Y:=Y) q ↔ BasedStep (Z:=Z) (Y:=Y) q := by
  constructor
  · rintro ⟨K,_,_,_,_,_,_,ν,_,_,_,a,ha,π,hp,hb,he⟩
    let b : Raw Z K := raw (Z:=Z) (ha.mk a) ha.measurable_mk
    have hi (z : Z.Y) : b.c 1 z = ha.mk a z := by
      change iterate (Z:=Z) (ha.mk a) (0+1) z = _
      rw [iter_next,Z.zero,iter_zero,mul_one]
    refine ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      ν,inferInstance,inferInstance,inferInstance,b,⟨π,hp,all_times (Y:=Y) b ν π ?_⟩,hb⟩
    have hh : ∀ᵐ x ∂Z.μ.prod ν, a x.1 = ha.mk a x.1 :=
      measurePreserving_fst.quasiMeasurePreserving.ae ha.ae_eq_mk
    filter_upwards [hh,he] with x hx h
    rw [skew, hi, ← hx, h]
  · rintro ⟨K,_,_,_,_,_,_,ν,_,_,_,a,p,hb⟩
    exact ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      ν,inferInstance,inferInstance,inferInstance,a.c 1,(a.meas 1).aemeasurable,p.π,p.mp,
      hb,p.intertwine 1⟩

end Katznelson.Lifting.One
end
