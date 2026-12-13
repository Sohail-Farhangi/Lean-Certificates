module

public import Szemeredi.CapSimple

/-! # Density for normal subgroups and the absence of cosets in a cap -/
@[expose] public section
noncomputable section
open Set
namespace Szemeredi.Cap

def imageOf (N : Subgroup F) := range (fun n : N => (rho n.val : Vec → Vec))
def closedImage (N : Subgroup F) := closure (imageOf N)

variable {N : Subgroup F} {T U : Lin}

theorem mem_closed_image {g : F} (hg : g ∈ N) :
    (rho g : Vec → Vec) ∈ closedImage N :=
  subset_closure ⟨⟨g,hg⟩,rfl⟩

theorem closed_proper (ht : (T : Vec → Vec) ∈ closedImage N) : Proper T := by
  apply (proper_iff_closure T).mpr
  refine closure_mono ?_ ht
  rintro _ ⟨n,rfl⟩
  exact ⟨n.val,rfl⟩

theorem closed_mul (ht : (T : Vec → Vec) ∈ closedImage N)
    (hu : (U : Vec → Vec) ∈ closedImage N) : ⇑(T*U : Lin) ∈ closedImage N := by
  let R (A : Vec → Vec) := fun p => A (U p)
  have hR : Continuous R := continuous_pi fun p => continuous_apply (U p)
  have hs : imageOf N ⊆ R ⁻¹' closedImage N := by
    rintro _ ⟨a,rfl⟩
    let L (A : Vec → Vec) := fun p => rho a.val (A p)
    have hL : Continuous L := continuous_pi fun p => (rho a.val).continuous.comp (continuous_apply p)
    have hsub : imageOf N ⊆ L ⁻¹' closedImage N := by
      rintro _ ⟨b,rfl⟩
      have hm := mem_closed_image (N.mul_mem a.property b.property)
      rw [map_mul] at hm
      exact hm
    exact closure_minimal hsub (isClosed_closure.preimage hL) hu
  exact closure_minimal hs (isClosed_closure.preimage hR) ht

/-- Requiring convergence of the inverse too makes the subgroup laws
immediate from separate continuity of composition. -/
def rotationClosure (N : Subgroup F) : Subgroup Lin where
  carrier := {T | (T : Vec → Vec) ∈ closedImage N ∧ ⇑(T⁻¹ : Lin) ∈ closedImage N}
  one_mem' := by
    have h := mem_closed_image N.one_mem
    rw [map_one] at h
    exact ⟨h,by rw [inv_one]; exact h⟩
  mul_mem' := by
    rintro T U ⟨ht,ht'⟩ ⟨hu,hu'⟩
    exact ⟨closed_mul ht hu,by rw [mul_inv_rev]; exact closed_mul hu' ht'⟩
  inv_mem' := by
    rintro T ⟨ht,ht'⟩
    exact ⟨ht',by rw [inv_inv]; exact ht⟩

theorem rotationClosure_ne_bot (hN : N ≠ ⊥) : rotationClosure N ≠ ⊥ := by
  obtain ⟨n,hn⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hN
  have hm : rho n.val ∈ rotationClosure N :=
    ⟨mem_closed_image n.property,by rw [← map_inv]; exact mem_closed_image (N.inv_mem n.property)⟩
  intro he
  rw [he,Subgroup.mem_bot] at hm
  exact hn (Subtype.ext (faithful (hm.trans (map_one rho).symm)))

variable [N.Normal]

theorem closed_conj_word (ht : (T : Vec → Vec) ∈ closedImage N) (g : F) :
    ⇑(rho g * T * (rho g)⁻¹ : Lin) ∈ closedImage N := by
  let C (A : Vec → Vec) := fun p => rho g (A ((rho g)⁻¹ p))
  have hc : Continuous C := continuous_pi fun p =>
    (rho g).continuous.comp (continuous_apply _)
  have hs : imageOf N ⊆ C ⁻¹' closedImage N := by
    rintro _ ⟨n,rfl⟩
    have h := mem_closed_image (Subgroup.Normal.conj_mem _ n.property g)
    rw [map_mul,map_mul,map_inv] at h
    exact h
  exact closure_minimal hs (isClosed_closure.preimage hc) ht

theorem closed_conj_axis (ht : (T : Vec → Vec) ∈ closedImage N) (i : Fin 2) (t : ℝ) :
    ⇑(rot i t * T * (rot i t)⁻¹ : Lin) ∈ closedImage N := by
  let L (u : ℝ) := fun p => spin i u (T (spin i (-u) p))
  have hL : Continuous L := by
    apply continuous_pi
    intro p
    by_cases hi : i = 0 <;> simp only [L,spin,hi,↓reduceIte] <;> fun_prop
  have hs : (reachable i : Set ℝ) ⊆ L ⁻¹' closedImage N := by
    rintro u ⟨g,hg⟩
    have hm := closed_conj_word ht g
    rw [hg] at hm
    exact hm
  exact closure_minimal hs (isClosed_closure.preimage hL) (dense_axis i t)

theorem closed_conj (ht : (T : Vec → Vec) ∈ closedImage N) (hu : Proper U) :
    ⇑(U*T*U⁻¹ : Lin) ∈ closedImage N := by
  obtain ⟨u,t,v,he⟩ := euler hu
  rw [he]
  simpa only [mul_inv_rev,mul_assoc] using
    closed_conj_axis (closed_conj_axis (closed_conj_axis ht 1 v) 0 t) 1 u

theorem closure_normal : NormalInRotations (rotationClosure N) := by
  intro T ht U hu
  refine ⟨closed_conj ht.1 hu,?_⟩
  rw [mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc]
  exact closed_conj ht.2 hu

/-- Every nontrivial normal subgroup has dense image in SO(3). -/
theorem normal_dense (hN : N ≠ ⊥) (T : Lin) :
    Proper T ↔ (T : Vec → Vec) ∈ closedImage N := by
  refine ⟨fun ht => ?_,closed_proper⟩
  have h : T ∈ rotationClosure N := simplicity (K := rotationClosure N)
    (fun _ h => closed_proper h.1)
    closure_normal (rotationClosure_ne_bot hN) ht
  exact h.1

theorem coset_dense (hN : N ≠ ⊥) (w : F) :
    DenseRange (fun n : N => act (w*n.val) north) := by
  let A := closure (range fun n : N => act (w*n.val) north)
  have ha : IsClosed A := isClosed_closure
  let L (U : Vec → Vec) := rho w (U north.val)
  have hc : Continuous L := (rho w).continuous.comp (continuous_apply _)
  have hs : imageOf N ⊆ L ⁻¹' (Subtype.val '' A) := by
    rintro _ ⟨n,rfl⟩
    exact ⟨_,subset_closure ⟨n,rfl⟩,by simp [act,L,lin_mul]⟩
  have hg (g : F) : act (w*g) north ∈ A := by
    have hm := closure_minimal hs
      ((ha.isCompact.image continuous_subtype_val).isClosed.preimage hc)
      ((normal_dense hN _).mp (rho_proper g))
    obtain ⟨p,hp,he⟩ := hm
    have he' : p = act (w*g) north := Subtype.ext (by rw [he]; simp [L,act,lin_mul])
    exact he' ▸ hp
  intro p
  apply dense_orbit.induction_on (p := fun x => x ∈ A) p ha
  intro g
  simpa only [mul_inv_cancel_left] using hg (w⁻¹*g)

theorem no_coset {c : ℝ} (hc : -1 < c) (w : F) (N : Subgroup F) [N.Normal] (hN : N ≠ ⊥) :
    ∃ n ∈ N, w*n ∉ B c := by
  have hs : height (turn 0 Real.pi north) < c := by
    change (rot 0 Real.pi north.val).1 < c
    rwa [north_formula,Real.cos_pi]
  obtain ⟨_,hx,n,rfl⟩ := mem_closure_iff.mp (coset_dense hN w (turn 0 Real.pi north))
    {p | height p < c} (isOpen_lt height_cont continuous_const) hs
  exact ⟨n.val,n.property,not_lt_of_ge (le_of_lt (show height (act (w*n.val) north) < c from hx))⟩

theorem not_pullback {c : ℝ} (hc : -1 < c) (hc' : c < 1) {H : Type*} [Group H]
    (π : F →* H) (hπ : ¬Function.Injective π) (D : Set H) : B c ≠ π ⁻¹' D := by
  intro he
  have hm : (1 : F) ∈ B c := by
    change c < height (act 1 north)
    rw [act_one]
    exact hc'
  obtain ⟨z,hz,hbad⟩ := no_coset hc 1 π.ker (mt π.ker_eq_bot_iff.mp hπ)
  rw [he,Set.mem_preimage] at hm hbad
  rw [map_mul,MonoidHom.mem_ker.mp hz,mul_one] at hbad
  exact hbad hm

end Szemeredi.Cap
