module

public import Szemeredi.CapDense

/-! # Orientation and density in the rotation group

We use the intrinsic definition of SO(3): linear automorphisms preserving
the Euclidean scalar product and the oriented volume of triples.
Convergence is pointwise on vectors, which in particular controls all
the entries of the matrix by testing the three basis vectors.
-/
@[expose] public section
noncomputable section
open Set
namespace Szemeredi.Cap

def triple (p q r : Vec) :=
  p.1 * (q.2.1*r.2.2 - q.2.2*r.2.1) +
  p.2.1 * (q.2.2*r.1 - q.1*r.2.2) +
  p.2.2 * (q.1*r.2.1 - q.2.1*r.1)

structure Proper (T : Lin) : Prop where
  scalar : ∀ p q, dot (T p) (T q) = dot p q
  oriented : ∀ p q r, triple (T p) (T q) (T r) = triple p q r

theorem Proper.mul {T U : Lin} (h : Proper T) (k : Proper U) : Proper (T*U) := by
  constructor
  · intro p q
    rw [lin_mul,lin_mul,h.scalar,k.scalar]
  · intro p q r
    rw [lin_mul,lin_mul,lin_mul,h.oriented,k.oriented]

theorem Proper.inv {T : Lin} (h : Proper T) : Proper T⁻¹ := by
  constructor
  · intro p q
    rw [← h.scalar (T⁻¹ p),← lin_mul,← lin_mul,mul_inv_cancel,lin_one,lin_one]
  · intro p q r
    rw [← h.oriented (T⁻¹ p),← lin_mul,← lin_mul,← lin_mul,mul_inv_cancel,lin_one,lin_one,lin_one]

theorem Proper.norm {T : Lin} (h : Proper T) (p : Vec) : sqN (T p) = sqN p := by
  rw [← dot_self,h.scalar,dot_self]

theorem rot_proper (i : Fin 2) (t : ℝ) : Proper (rot i t) := by
  refine ⟨rot_dot i t,fun p q r => ?_⟩
  change triple (spin i t p) (spin i t q) (spin i t r) = _
  calc
    _ = (Real.cos t^2 + Real.sin t^2) * triple p q r := by
      by_cases h : i = 0 <;> simp only [spin,h,↓reduceIte,triple] <;> ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq,one_mul]

theorem rho_proper (g : F) : Proper (rho g) := by
  induction g using FreeGroup.induction_on with
  | one => rw [map_one]; exact ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩
  | of i => rw [rho_of]; exact rot_proper _ _
  | inv_of i ih => rw [map_inv]; exact ih.inv
  | mul a b ha hb => rw [map_mul]; exact ha.mul hb

def east : Vec := (0,1,0)

theorem z_fixed {T : Lin} (ht : Proper T) (hn : T north.val = north.val) (p : Vec) :
    (T p).1 = p.1 := by
  have h := ht.scalar north.val p
  rw [hn] at h
  simpa [dot,north] using h

theorem basis_fixed {T : Lin} (ht : Proper T) (hn : T north.val = north.val)
    (he : T east = east) : T = 1 := by
  apply ContinuousLinearEquiv.ext
  funext p
  have hx := ht.scalar east p
  have hy := ht.oriented north.val east p
  rw [he] at hx
  rw [he,hn] at hy
  simp [dot,triple,east,north] at hx hy
  exact Prod.ext (z_fixed ht hn p) (Prod.ext hx hy)

theorem stabilizer {T : Lin} (ht : Proper T) (hn : T north.val = north.val) :
    ∃ v, T = rot 1 v := by
  have h := ht.norm east
  rw [sqN,z_fixed ht hn] at h
  have he : (T east).2.1 ^ 2 + (T east).2.2 ^ 2 = 1^2 := by
    simpa [sqN,east] using h
  obtain ⟨v,hx,hy⟩ := angle _ _ _ zero_le_one he
  have hr : rot 1 v east = T east := by
    change spin 1 v east = T east
    apply Prod.ext
    · exact (z_fixed ht hn east).symm
    · simp [spin,east] at hx hy ⊢
      exact Prod.ext hx hy
  refine ⟨v,?_⟩
  symm
  apply inv_mul_eq_one.mp
  apply basis_fixed ((rot_proper _ _).inv.mul ht)
  · have hfix : rot 1 v north.val = north.val := congrArg Subtype.val (turn_z_north v)
    rw [lin_mul,hn]
    exact (rot 1 v).symm_apply_eq.mpr hfix.symm
  · rw [lin_mul,← hr,← lin_mul,inv_mul_cancel,lin_one]

/-- Z-X-Z factorization. -/
theorem euler {T : Lin} (ht : Proper T) :
    ∃ u t v : ℝ, T = rot 1 u * (rot 0 t * rot 1 v) := by
  let p : S := ⟨T north.val,(ht.norm north.val).trans north.property⟩
  obtain ⟨u,hu⟩ := polar p
  let t := Real.arccos (height p)
  let R := rot 1 u * rot 0 t
  have hn : T north.val = R north.val := congrArg Subtype.val hu.symm
  have hfix : (R⁻¹*T) north.val = north.val := by
    rw [lin_mul,hn,← lin_mul,inv_mul_cancel,lin_one]
  obtain ⟨v,hv⟩ := stabilizer
    (((rot_proper 1 u).mul (rot_proper 0 t)).inv.mul ht) hfix
  exact ⟨u,t,v,by rw [← mul_assoc,← hv]; exact (mul_inv_cancel_left R T).symm⟩

/-- Closure in the space of maps with the topology of pointwise convergence. -/
def imageClosure := closure (range (fun g : F => (rho g : Vec → Vec)))

theorem proper_iff_closure (T : Lin) : Proper T ↔ (T : Vec → Vec) ∈ imageClosure := by
  constructor
  · intro ht
    have closed : IsClosed imageClosure := isClosed_closure
    have hinv (g : F) (f : Vec → Vec) (hf : f ∈ imageClosure) :
        (fun p => rho g (f p)) ∈ imageClosure := by
      let L (h : Vec → Vec) := fun p => rho g (h p)
      have hc : Continuous L := continuous_pi (fun p => (rho g).continuous.comp (continuous_apply p))
      have hs : range (fun h : F => (rho h : Vec → Vec)) ⊆ L ⁻¹' imageClosure := by
        rintro _ ⟨h,rfl⟩
        apply subset_closure
        exact ⟨g*h,by simp only [map_mul]; rfl⟩
      exact closure_minimal hs (closed.preimage hc) hf
    have hrotate (i : Fin 2) (t : ℝ) (f : Vec → Vec) (hf : f ∈ imageClosure) :
        (fun p => rot i t (f p)) ∈ imageClosure := by
      let L (a : ℝ) := fun p => rot i a (f p)
      have hc : Continuous L := continuous_pi fun p => spin_angle i (f p)
      have hs : (reachable i : Set ℝ) ⊆ L ⁻¹' imageClosure := by
        rintro a ⟨g,hg⟩
        change (fun p => rot i a (f p)) ∈ imageClosure
        rw [← hg]
        exact hinv g f hf
      exact closure_minimal hs (closed.preimage hc) (dense_axis i t)
    obtain ⟨u,t,v,he⟩ := euler ht
    have hid : (fun p : Vec => p) ∈ imageClosure := subset_closure ⟨1,by simp only [map_one]; rfl⟩
    rw [he]
    exact hrotate 1 u _ (hrotate 0 t _ (hrotate 1 v _ hid))
  · intro hc
    constructor
    · intro p q
      have h : IsClosed {f : Vec → Vec | dot (f p) (f q) = dot p q} :=
        isClosed_eq (by unfold dot; fun_prop) continuous_const
      exact closure_minimal (by rintro _ ⟨g,rfl⟩; exact (rho_proper g).scalar p q) h hc
    · intro p q r
      have h : IsClosed {f : Vec → Vec | triple (f p) (f q) (f r) = triple p q r} :=
        isClosed_eq (by unfold triple; fun_prop) continuous_const
      exact closure_minimal (by rintro _ ⟨g,rfl⟩; exact (rho_proper g).oriented p q r) h hc

end Szemeredi.Cap
