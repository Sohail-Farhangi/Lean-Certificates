module

public import PMix.Qualified
public import PCoeff.GroupingWide
public import PMix.OrbitHit
public import PMix.Spokes

/-! # A row orbit cannot annihilate a nonzero column

The two applications of exterior-square escape are different. First we
find a second row of the same orbit. Then we apply escape to both rows.
-/
@[expose] public section
noncomputable section
open Matrix
open scoped Matrix
namespace PMix.Wedge
variable {k : ℕ} {ι : Type*} {A : ι → Square k} {δ : ℝ} {x v : Row k}

theorem Wide.row_hit (h : Wide A δ) (hx : ∀ i, 0 < x i) (hv : v ≠ 0) :
    ∃ w : List ι, (x ᵥ* multiply A w) ⬝ᵥ v ≠ 0 := by
  by_contra! hf
  obtain ⟨s,hs⟩ : ∃ s, v s ≠ 0 := by
    by_contra! hz
    exact hv (funext hz)
  have hk := h.dim
  let i : Fin k := ⟨if s.val = 0 then 1 else 0, by split <;> omega⟩
  let j : Fin k := ⟨if s.val = 2 then 3 else 2, by split <;> omega⟩
  have hi : s ≠ i := by intro he; have he' := congrArg Fin.val he; simp only [i] at he'; split_ifs at he' <;> omega
  have hj : s ≠ j := by intro he; have he' := congrArg Fin.val he; simp only [j] at he'; split_ifs at he' <;> omega
  have hij : i ≠ j := by intro he; have he' := congrArg Fin.val he; simp only [i,j] at he'; split_ifs at he' <;> omega
  let b := (x i) • axis j - (x j) • axis i
  have hb : cross v b ≠ 0 := by
    intro he
    have he' := congrFun (congrFun he s) j
    simp [cross,b,axis,hi,hj,hij.symm,hs,(hx i).ne'] at he'
  have hu (l : ι) := (h.adm l).unit
  have he : cross x (axis j) ≠ 0 := by
    intro eq
    have e := congrFun (congrFun eq i) j
    simp [cross,axis,hij,(hx i).ne'] at e
  obtain ⟨w,hw⟩ := h.sep.hit hu hb he
  have hxy : cross x (x ᵥ* multiply A w) ≠ 0 := by
    intro eq
    have e := congrFun (congrFun eq i) j
    have ez : (x ᵥ* multiply A w) ⬝ᵥ b = 0 := by
      simpa only [b,dotProduct_sub,dotProduct_smul,dot_axis,smul_eq_mul,cross,Pi.zero_apply] using e
    apply hw
    rw [test_cross,hf,ez]
    ring
  obtain ⟨u,hh⟩ := h.sep.hit hu hb hxy
  apply hh
  rw [test_cross,vecMul_vecMul,← multiply_append,hf,hf]
  ring

end PMix.Wedge
