module

public import IET.SplitAction
public import IET.SplitTraceField

/-! # Field of definition of a generic affine chart

Q represents the quotient by the direction space. During the construction
we ask Q to commute with any additive coordinatewise operator preserving
its kernel. This is satisfied by row reduction with a coordinate complement.
The entries of Q and the value of Q at a point define the chart field.
-/

@[expose] public section
noncomputable section
namespace IET.Split.Frames

open Matrix
variable {ι κ K E : Type*} [Field K] [Field E] [Algebra K E]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
local notation "γ" => algebraMap K E

abbrev Tag (ι κ : Type*) := (ι × κ) ⊕ ((ι × κ) × (ι × κ))

def tag (Q : Module.End E (Matrix ι κ E)) (p : Matrix ι κ E) : Tag ι κ → E
  | .inl (i,j) => Q p i j
  | .inr ((i,j),(k,l)) => Q (single i j 1) k l

def definedOver (L : IntermediateField K E) (Q : Module.End E (Matrix ι κ E))
    (p : Matrix ι κ E) := ∀ i, tag Q p i ∈ L

theorem commute_linear (L : IntermediateField K E) (Q : Module.End E (Matrix ι κ E))
    (p : Matrix ι κ E) (hq : definedOver L Q p)
    (f : E →+ E)
    (hm : ∀ c ∈ L, ∀ x : E, f (x*c) = f x * c)
    (z : Matrix ι κ E) : (Q z).map f = Q (z.map f) := by
  have h (w : Matrix ι κ E) (r : ι) (t : κ) :
      Q w r t = ∑ i, ∑ j, w i j * Q (single i j 1) r t := by
    have he : w = ∑ i, ∑ j, w i j • single i j 1 := by
      ext a b
      simp [Matrix.sum_apply,single_apply,ite_and]
    conv_lhs => rw [he]
    simp only [map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  ext r t
  rw [Matrix.map_apply,h,h,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => hm _ (hq (.inr ((i,j),(r,t)))) _

structure Chart (W : Submodule E (Matrix ι κ E)) (Q : Module.End E (Matrix ι κ E)) : Prop where
  ker : ∀ z, Q z = 0 ↔ z ∈ W
  additive : ∀ f : E →+ E, (∀ z ∈ W, z.map f ∈ W) →
    ∀ z, Q (z.map f) = (Q z).map f

namespace Chart

variable {W : Submodule E (Matrix ι κ E)} {Q : Module.End E (Matrix ι κ E)}

theorem inv (h : Chart W Q) {L : IntermediateField K E}
    {p : Matrix ι κ E} (hq : definedOver L Q p) (P : E →ₗ[L] E) :
    ∀ z ∈ W, z.map P ∈ W := by
  intro z hz
  have hm (c : E) (hc : c ∈ L) (x : E) : P (x*c) = P x * c := by
    rw [mul_comm,mul_comm (P x)]
    exact map_smul P (⟨c,hc⟩ : L) x
  rw [← h.ker]
  have he := commute_linear L Q p hq P.toAddMonoidHom hm z
  rw [(h.ker z).mpr hz] at he
  rw [← show (0 : Matrix ι κ E).map P = Q (z.map P) from he]
  ext; exact map_zero P

theorem affine (h : Chart W Q) {L : IntermediateField K E}
    {p : Matrix ι κ E} (hq : definedOver L Q p) (P : E →ₗ[L] E)
    (hp : ∀ a : L, P a = a) {z : Matrix ι κ E} (hz : z - p ∈ W) :
    z.map P - p ∈ W := by
  rw [← h.ker,map_sub,sub_eq_zero] at hz ⊢
  change Q (z.map P.toAddMonoidHom) = Q p
  rw [h.additive P.toAddMonoidHom (h.inv hq P),hz]
  ext i j
  exact hp ⟨_,hq (.inl (i,j))⟩

theorem diff (h : Chart W Q) {L : IntermediateField K E}
    {p : Matrix ι κ E} (hq : definedOver L Q p)
    (D : Derivation ℤ E E) (hd : ∀ a : L, D a = 0)
    (z : Matrix ι κ E) (hz : z ∈ W ∨ z = p) : z.map D ∈ W := by
  have hm (c : E) (hc : c ∈ L) (x : E) : D (x*c) = D x * c := by
    rw [Derivation.leibniz,hd ⟨c,hc⟩,smul_zero,zero_add,smul_eq_mul,mul_comm]
  rw [← h.ker]
  have he := commute_linear L Q p hq D.toLinearMap.toAddMonoidHom hm z
  change (Q z).map D = Q (z.map D) at he
  rw [← he]
  rcases hz with h'|rfl
  · rw [(h.ker _).mpr h']
    ext; exact map_zero D
  ext i j
  exact hd ⟨_,hq (.inl (i,j))⟩

end Chart

namespace Generic
variable (G : Generic ι κ K E)

def ground (Q : Module.End E (Matrix ι κ E)) (p : Matrix ι κ K) : IntermediateField K E :=
  IntermediateField.adjoin K (Set.range (tag Q (G.twist p)))

theorem ground_def (Q : Module.End E (Matrix ι κ E)) (p : Matrix ι κ K) :
    definedOver (G.ground Q p) Q (G.twist p) :=
  fun i => IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)

theorem algebraic [CharZero E] (W : Submodule K (Matrix ι κ K)) (p v : Matrix ι κ K)
    (hv : Infinitesimal W p v) (Q : Module.End E (Matrix ι κ E))
    (h : Chart (G.chart W) Q) (i : ι) (k : κ) :
    IsAlgebraic (G.ground Q p) (G.twist v i k) := by
  apply G.detects W p v hv
  intro D hd
  exact ⟨fun _ hw => h.diff (G.ground_def Q p) D hd _ (.inl (G.mem_chart hw)),
    h.diff (G.ground_def Q p) D hd _ (.inr rfl)⟩

end Generic
end IET.Split.Frames
end
