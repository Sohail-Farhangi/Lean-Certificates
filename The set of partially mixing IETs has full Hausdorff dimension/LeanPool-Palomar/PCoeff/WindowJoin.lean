module

public import PCoeff.WindowSlice

/-! # Charging the largest centered window meeting an endpoint -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure

variable {ι X : Type*} {m n j : ℕ}

namespace Window
variable (W : Window ι X)


theorem slices_join {r : ℕ} {w : Word ι r} {E : Set (Word ι m)} {F : Set (Word ι n)}
    (hr : m+n = r)
    (h : slice w 0 m (by omega) ∈ E)
    (k : slice w m n (by omega) ∈ F) : w ∈ join r E F := by
  subst r
  refine ⟨rfl,_,h,_,k,?_⟩
  have he : slice w 0 m (by omega) = fun a ↦ w (Fin.castAdd n a) := by
    funext a
    simp only [slice,zero_add]
    rfl
  rw [he]
  change w = Fin.append (fun i ↦ w (Fin.castAdd n i)) (fun i ↦ w (Fin.natAdd m i))
  exact Fin.append_castAdd_natAdd.symm

theorem slice_bad {w : Word ι n} (hw : w ∈ W.allow n) {x : X} {i : ℤ}
    (hr : Reads W.letters x i w) {e : ℕ} (he : e+(2*j+1) ≤ n) (hh : W.hit x (i+e+j)) :
    slice w e (2*j+1) he ∈ W.bad j :=
  ⟨⟨x,i+e,hr.segment he,hh⟩,hw _ _ he⟩

end Window
end Pressure
end PMix.Fixed
