module
public import Katznelson.FlatSpace

@[expose] public section
noncomputable section
namespace Katznelson.Steps.Skew
open Function Set Filter Topology

variable {k : ℕ}

def angle (x : Multiplicative (V k)) : Torus k := fun i => ↑(x.toAdd i)
theorem flatEquivalent (x y : Multiplicative (V k)) :
    (x : X k) = y ↔ angle x = angle y := by
  rw [QuotientGroup.eq]
  change normal k (x⁻¹*y) ∈ lattice k ↔ _
  rw [map_mul,map_inv,← QuotientGroup.eq,equivalent];rfl

def flatBase (x : X k) : Torus k := angle (Quotient.out x)

@[simp] theorem flatBase_mk (x : Multiplicative (V k)) : flatBase (x : X k) = angle x :=
  (flatEquivalent _ _).mp (Quotient.out_eq _)

theorem flatQuotient (k : ℕ) : IsOpenQuotientMap (angle (k := k)) := by
  have hs : Surjective (fun t : ℝ => (↑t : UnitAddCircle)) :=
    QuotientAddGroup.mk_surjective
  have ho : IsOpenMap (fun t : ℝ => (↑t : UnitAddCircle)) :=
    QuotientAddGroup.isOpenMap_coe
  have hf : IsOpenMap (fun x : V k => (fun j => (↑(x j) : UnitAddCircle))) :=
    IsOpenMap.piMap (f := fun _ : Fin k => (fun t : ℝ => (↑t : UnitAddCircle)))
      (fun _ => ho) (Eventually.of_forall fun _ => hs)
  refine ⟨?_,continuous_pi (fun j => (AddCircle.continuous_mk' 1).comp
    ((continuous_apply j).comp (unwrap k).continuous)),hf.comp (unwrap k).isOpenMap⟩
  intro y
  choose x hx using fun i => hs (y i)
  exact ⟨Multiplicative.ofAdd x,funext hx⟩

theorem flatOnto (k : ℕ) : Bijective (flatBase (k := k)) := by
  constructor
  · intro x y
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
    rw [flatBase_mk,flatBase_mk,flatEquivalent]
    exact id
  intro y
  obtain ⟨x,hx⟩ := (flatQuotient k).surjective y
  exact ⟨x,(flatBase_mk x).trans hx⟩

def flatModel (k : ℕ) : (X k) ≃ₜ Torus k where
  toEquiv := Equiv.ofBijective flatBase (flatOnto k)
  continuous_toFun := by
    rw [← QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff]
    change Continuous (fun x : Multiplicative (V k) => flatBase (x : X k))
    simp_rw [flatBase_mk]
    exact (flatQuotient k).continuous
  continuous_invFun := by
    let e := Equiv.ofBijective flatBase (flatOnto k)
    rw [← (flatQuotient k).continuous_comp_iff]
    have hh : e.symm ∘ angle = (QuotientGroup.mk : Multiplicative (V k) → X k) := by
      funext x
      exact e.symm_apply_eq.mpr (flatBase_mk x).symm
    change Continuous (e.symm ∘ angle)
    rw [hh]
    exact QuotientGroup.continuous_mk

theorem flatCompact (k : ℕ) : CompactSpace (X k) := (flatModel k).symm.compactSpace

end Katznelson.Steps.Skew
end
