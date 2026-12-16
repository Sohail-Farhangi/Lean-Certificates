module
public import Katznelson.Table

@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Function Multiplicative NilBohr NilBohr.NilSystems NilBohr.NilSystems.Components NilBohr.Alweiss

open scoped Topology Manifold ContDiff
open NilBohr.Malcev
namespace View

variable {n k : ℕ} {V W : View n} {s : Data n k}

def bridge (V W : View n) := V.C.e.trans W.C.e.symm

theorem bridge_grid (x : V.D.G) : bridge V W x ∈ W.D.lattice ↔ x ∈ V.D.lattice := by
  rw [W.C.lattice,V.C.lattice]
  simp [bridge]

theorem bridge_one (h : V.Fits s) (g : W.Fits s) :
    bridge V W 1 = 1 := by
  have he : V.C.e 1 = W.C.e 1 := funext fun i => (h.2.1 i).trans (g.2.1 i).symm
  exact (congrArg W.C.e.symm he).trans (W.C.e.symm_apply_apply _)

theorem same_rule (h : V.Fits s) (g : W.Fits s) : V.rule = W.rule := by
  funext x i
  have he := unique_sample (h.1 i) (g.1 i) (V.continuous_coord i)
    (W.continuous_coord i) (fun v => congrArg ofAdd
      ((h.2.2 v i).trans (g.2.2 v i).symm))
  exact ofAdd.injective (congrFun he x)

theorem transport (h : V.Fits s) (g : W.Fits s) (x y z : V.D.G) :
    bridge V W (x * V.D.φ y * z) =
      bridge V W x * W.D.φ (bridge V W y) * bridge V W z := by
  let t : Input n := fun p =>
    if p.1 = 0 then V.C.e x p.2 else if p.1 = 1 then V.C.e y p.2 else V.C.e z p.2
  have he := congrFun (same_rule h g) t
  have h0 : arg 0 t = V.C.e x := rfl
  have h1 : arg 1 t = V.C.e y := rfl
  have h2 : arg 2 t = V.C.e z := rfl
  simp only [rule,val,h0,h1,h2,V.C.e.symm_apply_apply] at he
  exact (congrArg W.C.e.symm he).trans (W.C.e.symm_apply_apply _)

theorem bridge_mul (h : V.Fits s) (g : W.Fits s) (x y : V.D.G) :
    bridge V W (x*y) = bridge V W x * bridge V W y := by
  simpa only [map_one,mul_one,bridge_one h g] using transport h g x 1 y

theorem bridge_orbit (h : V.Fits s) (g : W.Fits s) (x : V.D.G) (j : ℕ) :
    bridge V W (V.D.orbit x j) = W.D.orbit (bridge V W x) j := by
  induction j with
  | zero => exact bridge_one h g
  | succ j ih =>
    have he := transport h g x (V.D.orbit x j) 1
    rw [bridge_one h g,mul_one,mul_one,ih] at he
    rw [V.D.orbit_succ,W.D.orbit_succ]
    exact he

end View

end Katznelson.Flag
end
