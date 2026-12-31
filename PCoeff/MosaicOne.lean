module

public import PCoeff.MosaicStripCount

/-! # Existence of a marked path from the class and the winding number -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}

variable {G F : Set ℝ}

variable {o : Fin k}


theorem one_visit (h : Axis p o w A B) (hx : ∀ i, 0 < x i)
    {b : ℕ} (hj : j ≠ w) (hi : i ≠ w)
    (hf : follows p x (List.replicate b w ++ [j]) a t)
    (hc : c ∈ base x) (ht : t ∈ base x)
    (he : c = a + p.jump x ⬝ᵥ (laps w m + atom i))
    (hb : b + flag o j ≤ m + flag o i) :
    Match p x (laps w m + atom i) a c ↔ keyRow p o w j = keyRow p o w i := by
  have hr := rail_of h
  constructor
  · rintro ⟨u,_,hu,hm⟩
    have hg : cost (height p (atom w)) u = -1 := by
      rw [cost,roof_eq h.1 hm,dotProduct_add,laps,dotProduct_smul,dot_atom,dot_atom,
        hr.hcount,hr.hcount,ite_eq_left rfl,ite_eq_right hi,smul_zero,zero_add]
    obtain ⟨q,rfl⟩ := hr.strip hx hf hj hu hg
    rw [append_vector,append_vector,atom_vec,lap_vector,lap_vector] at hm
    exact classify h hm
  intro hm
  obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le hb
  have hv := equal_mark (b := b) (m := m) (q := q) h.1 hm hq.symm
  refine ⟨List.replicate b w ++ [j] ++ List.replicate q w,by simp,follow_add hf ?_,?_⟩
  · apply hr.stride hx ht hc.1
    have ht' := endpoint h.1 hx hf
    rw [append_vector,lap_vector,atom_vec] at ht'
    have hh := jump_eq h.1 hv x
    rw [dotProduct_add,show laps w q = (q:ℝ) • atom w from rfl,dotProduct_smul,
      smul_eq_mul,dot_atom,hr.jump] at hh
    linarith only [hh,ht',he]
  rw [append_vector,append_vector,atom_vec,lap_vector,lap_vector]
  exact hv

end Mosaic

end PMix.Fixed
