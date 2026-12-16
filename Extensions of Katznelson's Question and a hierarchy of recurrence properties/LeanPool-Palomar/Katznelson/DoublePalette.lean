module
public import Katznelson.Terminal
public import NilBohr.Odd

@[expose] public section
noncomputable section
namespace Katznelson.Double
open Finset Classical

/-- Join the two parity graphs by *all* edges between them. -/
def distances (R : Set ℕ) : Set ℕ := ((fun r => 2*r) '' R) ∪ NilBohr.offTwo

variable {R : Set ℕ} {k : ℕ}

theorem no_zero (h : 0 ∉ R) : 0 ∉ distances R := by
  rintro (⟨r,hr,he⟩|hu)
  · change 2*r = 0 at he
    exact h ((show r = 0 by omega) ▸ hr)
  exact hu rfl

theorem cross {c : ℤ → Fin k} (hc : Proper (distances R) c) (i j : ℤ) :
    c (2*i) ≠ c (2*j+1) := by
  rcases le_total (2*i) (2*j+1) with h|h
  · let d := (2*j+1-2*i).toNat
    have hd : d ∈ distances R := Or.inr (show d % 2 ≠ 0 by unfold d; omega)
    have he := hc d hd (by unfold d; omega) (2*i)
    rw [show 2*i+(d:ℤ) = 2*j+1 by unfold d; omega] at he
    exact Ne.symm he
  let d := (2*i-(2*j+1)).toNat
  have hd : d ∈ distances R := Or.inr (show d % 2 ≠ 0 by unfold d; omega)
  have he := hc d hd (by unfold d; omega) (2*j+1)
  rwa [show 2*j+1+(d:ℤ) = 2*i by unfold d; omega] at he

theorem four_each (h : ChromaticNumber R 4) {c : ℤ → Fin k}
    (hc : Proper (distances R) c) (b : ℤ) :
    4 ≤ Fintype.card (Set.range fun i : ℤ => c (2*i+b)) := by
  let f := fun i : ℤ => c (2*i+b)
  let e := Fintype.equivFin (Set.range f)
  by_contra! hh
  apply h.2 _ hh
  refine ⟨fun i => e ⟨f i,i,rfl⟩,fun r hr hp i he => ?_⟩
  have hd : 2*r ∈ distances R := Or.inl ⟨r,hr,rfl⟩
  have hu : f (i+r) = f i := congrArg Subtype.val (e.injective he)
  apply hc (2*r) hd (by omega) (2*i+b)
  rwa [show 2*i+b+(↑(2*r):ℤ) = 2*(i+r)+b by push_cast; ring]

theorem eight (h : ChromaticNumber R 4) : ChromaticNumber (distances R) 8 := by
  constructor
  · obtain ⟨c,hc⟩ := h.1
    let f (x : ℤ) : Fin 8 := ⟨(x%2).toNat*4 + (c (x/2)).val,by have := (c (x/2)).isLt; omega⟩
    refine ⟨f,fun d hd hp x he => ?_⟩
    have hw := congrArg Fin.val he
    simp only [f] at hw
    have := (c (x/2)).isLt
    have := (c ((x+d)/2)).isLt
    rcases hd with ⟨r,hr,rfl⟩|ho
    · change 0 < 2*r at hp
      push_cast at hw
      apply hc r hr (by omega) (x/2)
      rw [show x / 2 + (r:ℤ) = (x+(↑(2*r):ℤ))/2 by omega]
      apply Fin.ext
      push_cast
      omega
    change d%2 ≠ 0 at ho
    omega
  rintro k hk ⟨c,hc⟩
  let E := Set.range fun i : ℤ => c (2*i+0)
  let O := Set.range fun i : ℤ => c (2*i+1)
  have hl : 4 ≤ Fintype.card E := four_each h hc 0
  have hr : 4 ≤ Fintype.card O := four_each h hc 1
  have hi : Function.Injective (Sum.elim (Subtype.val : E → Fin k) (Subtype.val : O → Fin k)) := by
    rintro (a|a) (b|b) he
    · exact congrArg Sum.inl (Subtype.ext he)
    · obtain ⟨i,hi⟩ := a.property
      obtain ⟨j,hj⟩ := b.property
      exact (cross hc i j (by simpa using hi.trans ((show a.val = b.val from he).trans hj.symm))).elim
    · obtain ⟨i,hi⟩ := b.property
      obtain ⟨j,hj⟩ := a.property
      exact (cross hc i j (by simpa using hi.trans ((show a.val = b.val from he).symm.trans hj.symm))).elim
    exact congrArg Sum.inr (Subtype.ext he)
  have := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_sum,Fintype.card_fin] at this
  change Fintype.card E + Fintype.card O ≤ k at this
  omega

end Katznelson.Double
end
