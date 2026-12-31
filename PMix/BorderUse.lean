module

public import PMix.BorderChart

/-! # Consequences of the collar bound for close chart points -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



theorem target_iff (u : U.states ω) (x : (A.Frame u).Points) (i : Fin (n+2)) :
    x ∈ A.target u i ↔ (A.Frame u).label x = i ∧ (A.Frame u).ht x < δ/6 := by
  have hv := reversal_valid (n+1)
  constructor
  · exact fun hp ↦ ⟨piece_unique (A.layout u).pos (Return.in_piece (A.Frame u) x) hp.1
      (hv.2.2 _).1 (hv.2.2 _).1,hp.2.2⟩
  rintro ⟨rfl,h⟩
  exact ⟨Return.in_piece (A.Frame u) x,((A.Frame u).ht_in x).1,h⟩

theorem clear_of_close (u : U.states ω) {x y : (A.Frame u).Points} {L : ℝ}
    (hx : x ∉ A.boundary u L)
    (hd : dist ((A.Frame u).read x) ((A.Frame u).read y) < L) :
    (A.Frame u).label x = (A.Frame u).label y ∧
    x ∉ (A.Frame u).collar L ∧ y ∉ (A.Frame u).collar L ∧
    ∀ i, x ∈ A.target u i ↔ y ∈ A.target u i := by
  let i := (A.Frame u).label x
  have hi := Return.in_piece (A.Frame u) x
  have hm := Border.clear (p := (A.Frame u).read x) (q := (A.Frame u).read y)
    (W := δ⁻¹) (y := δ/6) (r := u.val.1.2 i) hi ((A.Frame u).ht_in x)
    ((A.bounds u).1.1.2 i) ((A.bounds u).1.2.2 i)
    (fun h ↦ hx (show (A.Frame u).read x ∈ margin u δ L from mem_iUnion.mpr ⟨i,h⟩)) hd
  have hv := reversal_valid (n+1)
  have he : (A.Frame u).label x = (A.Frame u).label y :=
    piece_unique (A.layout u).pos (i := i) hm.1 (Return.in_piece (A.Frame u) y)
      (hv.2.2 _).1 (hv.2.2 _).1
  refine ⟨he,not_lt.mpr hm.2.1,?_,?_⟩
  · change ¬ _ < _
    rw [← he]
    exact not_lt.mpr hm.2.2.1
  intro j
  rw [A.target_iff,A.target_iff,he]
  exact and_congr_right fun _ ↦ hm.2.2.2

end Admitted
end PMix.Reversal.Atlas
