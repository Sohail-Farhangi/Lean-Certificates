module
public import Witness.Exhaust
public import Witness.Chain
/-! Refining the palette remembers every old translated point, before
the old center and old blocks are chosen. -/
@[expose] public section
noncomputable section
namespace Witness.PET
open Finset
variable {L G : Type} [AddCommGroup L] [AddCommGroup G]
  {g : Gauge L} {l : ℕ → L} {P : Set (MapB G)} {s : Block} {u : MapB G}

def Reduced (g : Gauge L) (l : ℕ → L) (P : Set (MapB G)) (s : Block) (u : MapB G) : Prop :=
  ∀ t, s ⊆ t → ∃ Q : Set (MapB G), Finds g l Q t ∧
    ∀ p ∈ P, ∀ D ⊆ t, Disjoint D s →
      shift u p D ∈ Q ∨ ∀ E, Disjoint E t → shift u p D E = 0

theorem Reduced.refineColors (red : Reduced g l P s u) (hP : P.Finite)
    (t : Block) (hst : s ⊆ t) (X : Set G) (hX : X.Finite)
    (v : L) (ε : ℝ) (he : 0 < ε) (C : Type) [Finite C] [Nonempty C] :
    ∃ t', t ⊆ t' ∧ ∃ Y : Set G, Y.Finite ∧ ∀ c : G → C,
      ∃ z ∈ Y, ∃ E ⊆ t', RightBlock g l t v ε E ∧
        ∀ x ∈ X, ∀ D ⊆ t, Disjoint D s → ∀ p ∈ P,
          c (z + x - u E + p (D ∪ E)) = c (z + (x + p D)) := by
  classical
  obtain ⟨Q,hf,hq⟩ := red t hst
  let offs := Set.image2 (fun (p : MapB G) D => p D) P (↑t.powerset)
  have ofn : offs.Finite := hP.image2 _ (finite_toSet _)
  let A := Set.image2 (· + ·) X offs
  have afn : A.Finite := hX.image2 _ ofn
  let _ := afn.fintype
  obtain ⟨t',htt,Y,hy,hr⟩ := hf v ε he (A → C)
  refine ⟨t',htt,Y,hy,?_⟩
  intro c
  let col := fun z : G => fun a : A => c (z + a.val)
  obtain ⟨z,hz,E,hE,hb,hm⟩ := hr col
  refine ⟨z,hz,E,hE,hb,?_⟩
  intro x hx D hd hds p hp
  have hcol : col (z + shift u p D E) = col z := by
    rcases hq p hp D hd hds with h | h
    · exact hm _ h
    · rw [h E hb.2.1, add_zero]
  have ha : x + p D ∈ A :=
    ⟨x,hx,p D,⟨p,hp,D,mem_powerset.mpr hd,rfl⟩,rfl⟩
  rw [show z + x - u E + p (D ∪ E) = z + shift u p D E + (x + p D) by
    unfold shift; abel]
  exact congrFun hcol ⟨_,ha⟩

end Witness.PET
