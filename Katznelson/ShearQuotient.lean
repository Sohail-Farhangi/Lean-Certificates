module
public import Katznelson.ShearLattice

@[expose] public section
noncomputable section
namespace Katznelson.Steps.Skew
open Function Set Filter Topology

variable {k : ℕ}
abbrev Torus (k : ℕ) := Fin k → UnitAddCircle

def π (x : G k) : Torus k := fun i => ↑(x.v i)
def base (x : G k ⧸ lattice k) : Torus k := π (Quotient.out x)

@[simp] theorem base_mk (x : G k) : base (x : G k ⧸ lattice k) = π x :=
  (equivalent _ _).mp (Quotient.out_eq _)

theorem quotient (k : ℕ) : IsOpenQuotientMap (π (k := k)) := by
  have hs : Surjective (fun t : ℝ => (↑t : UnitAddCircle)) :=
    QuotientAddGroup.mk_surjective
  have ho : IsOpenMap (fun t : ℝ => (↑t : UnitAddCircle)) :=
    QuotientAddGroup.isOpenMap_coe
  have hf : IsOpenMap (fun x : V k => (fun j => (↑(x j) : UnitAddCircle))) :=
    IsOpenMap.piMap (f := fun _ : Fin k => (fun t : ℝ => (↑t : UnitAddCircle)))
      (fun _ => ho) (Eventually.of_forall fun _ => hs)
  refine ⟨?_,continuous_pi (fun j => (AddCircle.continuous_mk' 1).comp
    ((continuous_apply j).comp vc)),hf.comp (isOpenMap_fst.comp (chart k).isOpenMap)⟩
  intro y
  choose x hx using fun i => hs (y i)
  exact ⟨⟨x,0⟩,funext hx⟩

theorem onto (k : ℕ) : Bijective (base (k := k)) := by
  constructor
  · intro x y
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
    rw [base_mk,base_mk,equivalent]
    exact id
  intro y
  obtain ⟨x,hx⟩ := (quotient k).surjective y
  exact ⟨x,(base_mk x).trans hx⟩

def model (k : ℕ) : (G k ⧸ lattice k) ≃ₜ Torus k where
  toEquiv := Equiv.ofBijective base (onto k)
  continuous_toFun := by
    rw [← QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff]
    change Continuous (fun x : G k => base (x : G k ⧸ lattice k))
    simp_rw [base_mk]
    exact (quotient k).continuous
  continuous_invFun := by
    let e := Equiv.ofBijective base (onto k)
    rw [← (quotient k).continuous_comp_iff]
    have hh : e.symm ∘ π = (QuotientGroup.mk : G k → G k ⧸ lattice k) := by
      funext x
      exact e.symm_apply_eq.mpr (base_mk x).symm
    change Continuous (e.symm ∘ π)
    rw [hh]
    exact QuotientGroup.continuous_mk

theorem compact (k : ℕ) : CompactSpace (G k ⧸ lattice k) := (model k).symm.compactSpace

end Katznelson.Steps.Skew
end
