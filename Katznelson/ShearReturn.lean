module
public import Katznelson.ShearQuotient
public import Katznelson.ShearDiscrete
public import Katznelson.ShearCentral
public import Katznelson.ShearLie
public import Katznelson.PowerTest

@[expose] public section
noncomputable section
namespace Katznelson.Steps.Skew
open Function Set Filter Topology

open NilBohr.NilSystems
variable {s : ℕ} {D : Set ℕ}

theorem skew_point (h : PointTest (s+1) D) (g x : G (s+1)) (U : Set (Torus (s+1)))
    (ho : IsOpen U) (hx : π x ∈ U) :
    ∃ n ∈ D, 0 < n ∧ π (g^n*x) ∈ U := by
  obtain ⟨_,hL⟩ := lie (s+1)
  let : Group.IsNilpotent (G (s+1)) := Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨_,nil s⟩
  let : DiscreteTopology (lattice (s+1)) := discrete _
  let : CompactSpace (G (s+1) ⧸ lattice (s+1)) := compact _
  let M : Nilrotation := { E := V (s+1), G := G (s+1), Γ := lattice (s+1), g := g }
  have hx' : model (s+1) x ∈ U := by
    change base (x : G (s+1) ⧸ lattice (s+1)) ∈ U
    rw [base_mk];exact hx
  obtain ⟨n,hn,hp,hr⟩ := h M (nil s) x _ (ho.preimage (model (s+1)).continuous) hx'
  exact ⟨n,hn,hp,by
    change base (↑(g^n*x) : G (s+1) ⧸ lattice (s+1)) ∈ U at hr
    rwa [base_mk] at hr⟩

def drift (k : ℕ) (β : ℝ) : G k := ⟨fun i => if i.val = 0 then β else 0,1⟩

theorem drift_one {k : ℕ} (β : ℝ) (x : G k) {a : Stream} (ha : ∀ i : Fin k, π x i = a i)
    (i : Fin k) : π (drift k β*x) i = step (↑β) a i := by
  obtain ⟨i,hi⟩ := i
  change (↑((drift k β*x).v ⟨i,hi⟩) : UnitAddCircle) = _
  rw [mul_v,drift]
  simp only [Pi.add_apply,A_one,shear,AddCircle.coe_add]
  cases i with
  | zero => simpa [step,π,add_comm] using congrArg (fun w => (↑β : UnitAddCircle) + w) (ha ⟨0,hi⟩)
  | succ i =>
    simp [step]
    exact congrArg₂ (· + ·) (ha ⟨i+1,hi⟩) (ha ⟨i,by omega⟩)

end Katznelson.Steps.Skew
end
