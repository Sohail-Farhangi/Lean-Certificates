module

public import PCoeff.Window

/-! # Heredity of the necessary test -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure

variable {ι X : Type*} {m n j : ℕ}

namespace Window
variable (W : Window ι X)


def slice (w : Word ι n) (e : ℕ) (m : ℕ) (he : e+m ≤ n) : Word ι m :=
  fun a ↦ w ⟨e+a.val,by omega⟩

theorem allow_slice {w : Word ι n} (hw : w ∈ W.allow n) {e : ℕ} (he : e+m ≤ n) :
    slice w e m he ∈ W.allow m := by
  intro s j hs
  have h := hw (e+s) j (by omega)
  convert h using 2
  funext a
  unfold slice
  simp [add_assoc]

theorem append_allow {u : Word ι m} {v : Word ι n}
    (h : Fin.append u v ∈ W.allow (m+n)) : u ∈ W.allow m ∧ v ∈ W.allow n := by
  have hl : slice (Fin.append u v) 0 m (by omega) = u := by
    funext a
    simp only [slice,zero_add]
    exact Fin.append_left _ _ _
  have hr : slice (Fin.append u v) m n (by omega) = v := by
    funext a
    exact Fin.append_right _ _ _
  exact ⟨hl ▸ W.allow_slice h (e := 0) (m := m) (by omega),
    hr ▸ W.allow_slice h (e := m) (m := n) le_rfl⟩

end Window
end Pressure
end PMix.Fixed
