module
public import Revision.XQInside
public import Revision.XQMove

/-! The finite list of successful translates and the cumulative times at which they work. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial

abbrev Logbook := Finset (ℤ × ℤ)
variable {X : Type} [MetricSpace X] {T : System X} {V : Pol → Set X} {W Z : Set X}
    {F P : Finset Pol} {d : ℕ} {x : X} {L : Finset ℤ} {B : Logbook} {l : ℤ}

def archive (T : System X) (F : Finset Pol) (B : Logbook) (V : Pol → Set X) :=
  {x | ∀ a ∈ B, ∀ p ∈ F, T (p.eval a.2) (T a.1 x) ∈ V p}

def band (T : System X) (P : Finset Pol) (B : Logbook) (Z : Set X) :=
  Z ∩ {x | ∀ a ∈ B, ∀ p ∈ P, T (p.eval a.2) x ∈ Z}

def growLog (B : Logbook) (i n : ℤ) : Logbook :=
  insert (i,n) (B.image fun a => (a.1,a.2+n))

def saved (T : System X) (F P : Finset Pol) (V : Pol → Set X) (L : Finset ℤ)
    (Z : Set X) (l : ℤ) (B : Logbook) (x : X) :=
  (∀ a ∈ B, a.1 ∈ L ∧ l ≤ a.2) ∧ x ∈ archive T F B V ∧ x ∈ band T P B Z

theorem archive_open (hr : Ready T F d V W x) (B : Logbook) :
    IsOpen (archive T F B V) := by
  simp only [archive,Set.ofPred_forall]
  exact isOpen_biInter_finset fun a _ => isOpen_biInter_finset fun p hp =>
    (hr.opens p hp).preimage ((T.cont _).comp (T.cont _))

variable [CompactSpace X] [Fact (Distal T)]
theorem band_open (hz : Region T Z) (P : Finset Pol) (B : Logbook) : Region T (band T P B Z) :=
  hz.inter (Region.all B (fun a => {y | ∀ q ∈ P, T (q.eval a.2) y ∈ Z})
    (fun a _ => Region.all P (fun q => T (q.eval a.2) ⁻¹' Z) fun _ _ => hz.pull _))


end Katznelson.Progression
end
