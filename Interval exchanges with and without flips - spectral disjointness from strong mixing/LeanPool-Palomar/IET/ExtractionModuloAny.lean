module

public import IET.ClockScalarKernel

/-! # Transport for arbitrary lifts of the middle layer -/

@[expose] public section
noncomputable section

namespace IET.Slide

open IET.Coefficient IET.Vertex
open scoped Matrix

variable {ι Δ F K : Type*} [AddCommGroup Δ] [Field F] [Field K] [Fintype ι] [DecidableEq ι]
  {u v u' v' : List ι} {w : ι → List ι} (m : Moves u v u' v' w)
  (φ : Laurent Δ →+* F) (g : ι → Δ)
  (hu : OrderList u) (hv : OrderList v) (hu' : OrderList u') (hv' : OrderList v')
  {p : ι → Kˣ} {σ : K ≃+* F} (h : Compatible σ p (labels φ (next g w)))

theorem Moves.change_middle_any (y : Cycles (labels φ g)) (x : ι → F)
    (hx : period hu hv (labels φ g) y = (line (labels φ g)).mkQ x) :
    period hu' hv' p (m.changeCycles φ g h y) =
      (line p).mkQ (σ.symm ∘ (B φ g w *ᵥ x)) := by
  obtain ⟨z,hz,he⟩ := m.change_middle φ g hu hv hu' hv' h y
  have hh : (line (labels φ (next g w))).mkQ (B φ g w *ᵥ z) =
      (line (labels φ (next g w))).mkQ (B φ g w *ᵥ x) :=
    congrArg (m.classes φ g) (hz.symm.trans hx)
  rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,Submodule.ker_mkQ] at hh
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hh
  rw [he,← sub_eq_zero,← map_sub,← LinearMap.mem_ker,Submodule.ker_mkQ]
  refine Submodule.mem_span_singleton.mpr ⟨σ.symm a,?_⟩
  funext i
  simpa only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,cob,map_sub,map_mul,map_one,
    Function.comp_apply,h.symm i] using congrArg σ.symm (congrFun ha i)

end IET.Slide
end
