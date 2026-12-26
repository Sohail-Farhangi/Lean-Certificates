module

public import IET.ExtractionMeasurableDenominator

/-! # Polynomial tests for membership in a field of parameters -/

@[expose] public section
noncomputable section
namespace IET.Extraction.Regular

open Filter MeasureTheory Module

variable {X K E : Type*} [MeasurableSpace X] [Field K] [Field E] [Algebra K E]
    {J : Regular X K} {u v : X → E}

variable {ι m : Type*} [Fintype m]

/-- E-span of relations whose coordinates and evaluated sum both lie in L. -/
def relations (L : IntermediateField K E) (z : m → E) :=
  Submodule.span E {v | (∀ i, v i ∈ L) ∧ Fintype.linearCombination E z v ∈ L}

/-- Taking E-span introduces no new relations over L: project all the
coefficients back to L by an L-linear functional equal to one at one. -/
theorem mem_relations {L : IntermediateField K E} {z v : m → E} (hv : ∀ i, v i ∈ L) :
    v ∈ relations L z ↔ Fintype.linearCombination E z v ∈ L := by
  refine ⟨fun h => ?_,fun h => Submodule.subset_span ⟨hv,h⟩⟩
  let e : L →ₗ[L] E := Algebra.linearMap L E
  obtain ⟨p,hp⟩ := e.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (show Function.Injective e from Subtype.val_injective))
  have hp' (w : E) (hw : w ∈ L) : (p w : E) = w := by
    have hh : p w = ⟨w,hw⟩ := LinearMap.congr_fun hp (⟨w,hw⟩ : L)
    rw [hh]
  have aux (u : m → E) (hu : u ∈ relations L z) :
      ∀ t : E, Fintype.linearCombination E z (fun i => (p (t * u i) : E)) ∈ L := by
    induction hu using Submodule.span_induction with
    | mem v hv =>
      intro t
      have he (i) : (p (t * v i) : E) = (p t : E) * v i := by
        let w : L := ⟨v i,hv.1 i⟩
        rw [mul_comm t,mul_comm (p t : E)]
        exact congrArg Subtype.val (map_smul p w t)
      have he' : (fun i => (p (t * v i) : E)) = (p t : E) • v := funext he
      rw [he',map_smul,smul_eq_mul]
      exact L.mul_mem (p t).property hv.2
    | zero => intro t; simp [Fintype.linearCombination_apply]
    | add v w _ _ hv hw =>
      intro t
      have he : (fun i => (p (t * (v+w) i) : E)) =
          (fun i => (p (t * v i) : E)) + (fun i => (p (t * w i) : E)) := by
        funext i
        rw [Pi.add_apply,mul_add,map_add]
        rfl
      rw [he,map_add]
      exact L.add_mem (hv t) (hw t)
    | smul r v _ hv =>
      intro t
      simp only [Pi.smul_apply,smul_eq_mul,← mul_assoc]
      exact hv (t*r)
  have he : (fun i => (p (1 * v i) : E)) = v :=
    funext fun i => by rw [one_mul,hp' _ (hv i)]
  exact he ▸ aux v h 1

def augmented (z : m → E) (Y : ι → E) (s : Finset (List ι)) (i : Option m × s) :=
  mon Y i.2.val * i.1.elim 1 z

def readCoeffs (K : Type*) [Field K] [Algebra K E] (Y : ι → E) (s : Finset (List ι)) :
    (Option m × s → K) →ₗ[K] (m → E) where
  toFun u i := monMap K Y s (fun t => u (some i,t))
  map_add' := by
    intro u v
    funext i
    exact map_add (monMap K Y s) (fun t => u (some i,t)) (fun t => v (some i,t))
  map_smul' := by
    intro a u
    funext i
    exact map_smul (monMap K Y s) a (fun t => u (some i,t))

theorem augmented_sum (z : m → E) (Y : ι → E) (s : Finset (List ι))
    (u : Option m × s → K) :
    Fintype.linearCombination K (augmented z Y s) u =
      monMap K Y s (fun t => u (none,t)) +
        Fintype.linearCombination E z (readCoeffs K Y s u) := by
  rw [Fintype.linearCombination_apply,Fintype.sum_prod_type,Fintype.sum_option]
  simp only [monMap,readCoeffs,LinearMap.coe_mk,AddHom.coe_mk,
    Fintype.linearCombination_apply,augmented,Option.elim_none,Option.elim_some,
    mul_one,smul_eq_mul,Finset.sum_mul,smul_mul_assoc]

end IET.Extraction.Regular
end
