module

public import IET.ClockRebase

/-!
# Long products with field changes

The test for compatibility is solely on the letter labels. All statements
compare the actual endpoint spaces over the two fields, with the map m
in source coordinates and the target regarded through σ.
-/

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

def Moves.changeCycles (y : Cycles (labels φ g)) : Cycles p :=
  h.symm.cycleMap (m.cycles φ g y)

def Moves.changeKernel (y : (period hu hv (labels φ g)).ker) : (period hu' hv' p).ker :=
  h.symm.onKernel hu' hv' (m.kernelMap φ g hu hv hu' hv' y)

theorem Moves.change_cycles (y : Cycles (labels φ g)) :
    σ ∘ (m.changeCycles φ g h y).val = m.reverse φ g y.val := by
  rw [m.reverse_cycles]
  funext i
  exact σ.apply_symm_apply _

theorem Moves.change_ker (y : (period hu hv (labels φ g)).ker) :
    (m.changeKernel φ g hu hv hu' hv' h y).val = m.changeCycles φ g h y.val := rfl

theorem Moves.change_matrix (hq : ∃ i, labels φ g i ≠ 1) (hp : ∃ i, p i ≠ 1) :
    ∃ A : Matrix (ι × Bool) (ι × Bool) (Laurent Δ),
      (∀ i j v, (A i j).coeff v ∈ ({0,1} : Set ℂ)) ∧
      ∀ y, (A.map φ) *ᵥ coordinates hu hv hq y =
        σ ∘ coordinates hu' hv' hp (m.changeKernel φ g hu hv hu' hv' h y) := by
  have hq' := m.next_nontrivial φ g hq
  obtain ⟨A,hA,ha⟩ := m.kernel_matrix φ g hu hv hu' hv' hq hq'
  refine ⟨A,hA,?_⟩
  intro y
  rw [ha,changeKernel,h.symm.coord hu' hv' hq' hp]
  funext i
  exact (σ.apply_symm_apply _).symm

theorem Moves.change_middle (y : Cycles (labels φ g)) :
    ∃ x, period hu hv (labels φ g) y = (line (labels φ g)).mkQ x ∧
      period hu' hv' p (m.changeCycles φ g h y) =
        (line p).mkQ (σ.symm ∘ (B φ g w *ᵥ x)) := by
  let P := (m.transfer φ g).some
  obtain ⟨hd,hp,hc⟩ := rep_spec hu hv y
  have hvd : Valid u v (labels φ g) (rep hu hv y) := ⟨hd,_,_,hp⟩
  obtain ⟨hd',c,e,hp'⟩ := h.symm.valid (P.valid _ hvd)
  refine ⟨_,period_eq hu hv y hd hp hc,?_⟩
  have he : Endpoint.cycle (rebase σ.symm (P.T (rep hu hv y))) =
      (m.changeCycles φ g h y).val := by
    rw [rebase_cycle,P.cycle_map m φ g hvd hc]
    rfl
  rw [period_eq hu' hv' _ hd' hp' he,h.symm.cochain,P.forward _ hvd]

end IET.Slide

end
