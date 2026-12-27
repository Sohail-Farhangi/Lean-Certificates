module
public import Revision.XEStation

/-! A progression can be read from any chosen coordinate, with all slopes recentered there. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive
variable {X : Type} [MetricSpace X] {T : System X}

variable {I : Type}
def space (T : System X) (u : I → ℤ) : Set (I → X) :=
  closure (Set.range fun a : ℤ × X => fun i => T (u i*a.1) a.2)

def omitAt (j : I) (z : I → X) : {i // i ≠ j} → X := fun i => z i
def shiftAt (u : I → ℤ) (j : I) (i : {i // i ≠ j}) := u i - u j
theorem readAt (u : I → ℤ) {z : I → X} (h : z ∈ space T u) (j : I) :
    omitAt j z ∈ tail (lines T (shiftAt u j)) (z j) := by
  have hc : Continuous fun w : I → X => (w j,omitAt j w) :=
    (continuous_apply _).prodMk (continuous_pi fun _ => continuous_apply _)
  change (z j,omitAt j z) ∈ lines T (shiftAt u j)
  refine Set.MapsTo.closure (t:=Set.range (fun a : ℤ × X => row T (shiftAt u j) a.1 a.2)) ?_ hc h
  rintro _ ⟨⟨n,x⟩,rfl⟩
  refine ⟨(n,T (u j*n) x),Prod.ext rfl (funext fun i => ?_)⟩
  change T ((u i-u j)*n) (T (u j*n) x) = T (u i*n) x
  rw [← T.add,sub_mul,sub_add_cancel]

theorem putAt (u : I → ℤ) {z : I → X} (j : I)
    (h : omitAt j z ∈ tail (lines T (shiftAt u j)) (z j)) : z ∈ space T u := by
  classical
  let f (a : Tuple X {i // i ≠ j}) (i : I) := if h : i = j then a.1 else a.2 ⟨i,h⟩
  have hc : Continuous f := by
    apply continuous_pi
    intro i
    by_cases hi : i = j
    · simpa only [f,dite_eq_left hi] using
        (continuous_fst (X:=X) (Y:={i // i ≠ j} → X))
    simpa only [f,dite_eq_right hi] using
      (show Continuous (fun a : Tuple X {i // i ≠ j} => a.2 ⟨i,hi⟩) from
        (continuous_apply _).comp continuous_snd)
  have hz : f (z j,omitAt j z) = z := by
    ext i
    by_cases hi : i = j <;> simp [f,hi,omitAt]
  rw [← hz]
  change (z j,omitAt j z) ∈ lines T (shiftAt u j) at h
  refine Set.MapsTo.closure (t:=Set.range (fun a : ℤ × X => fun i => T (u i*a.1) a.2))
    ?_ hc h
  rintro _ ⟨⟨n,x⟩,rfl⟩
  refine ⟨(n,T (-(u j*n)) x),funext fun i => ?_⟩
  change T (u i*n) (T (-(u j*n)) x) = f (row T (shiftAt u j) n x) i
  rw [← T.add]
  by_cases hi : i = j
  · simp [f,hi,row,T.zero]
  simp [f,hi,row,shiftAt,add_mul,sub_eq_add_neg]


end Katznelson.Progression
end
