module

public import IET.SplitLie

/-! # Infinitesimal symmetries of an affine space of maps

Encode a map B → A as an upper-right block in End(A × B). The
infinitesimal left-right action then becomes an ordinary commutator.
-/

@[expose] public section
noncomputable section
namespace IET.Split

open Module LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B]

def upper : (B →ₗ[K] A) →ₗ[K] End K (A × B) where
  toFun v := (LinearMap.inl K A B).comp (v.comp (LinearMap.snd K A B))
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

theorem upper_inj : Function.Injective (upper (K := K) (A := A) (B := B)) := by
  intro v w he
  ext b
  exact congrArg Prod.fst (DFunLike.congr_fun he (0,b))

theorem upper_comm (a : End K A) (b : End K B) (v : B →ₗ[K] A) :
    ⁅a.prodMap b,upper v⁆ = upper (a.comp v - v.comp b) := by
  ext z <;> simp [Ring.lie_def,upper]

theorem bracket_mem (W : Submodule K (B →ₗ[K] A)) (a c : End K A) (b d : End K B)
    (h : ∀ v ∈ W, a.comp v - v.comp b ∈ W) (h' : ∀ v ∈ W, c.comp v - v.comp d ∈ W)
    (p : B →ₗ[K] A) (hp : a.comp p - p.comp b ∈ W) (hp' : c.comp p - p.comp d ∈ W) :
    (⁅a,c⁆ : End K A).comp p - p.comp ⁅b,d⁆ ∈ W := by
  have he : (⁅a,c⁆ : End K A).comp p - p.comp ⁅b,d⁆ =
      (a.comp (c.comp p - p.comp d) - (c.comp p - p.comp d).comp b) -
        (c.comp (a.comp p - p.comp b) - (a.comp p - p.comp b).comp d) := by
    apply upper_inj
    rw [← upper_comm,map_sub,← upper_comm a b,← upper_comm c d,← upper_comm c d,
      ← upper_comm a b]
    change ⁅⁅a.prodMap b,c.prodMap d⁆, upper p⁆ = _
    rw [lie_lie]
  rw [he]
  exact W.sub_mem (h _ hp') (h' _ hp)

def Block (W : Submodule K (B →ₗ[K] A)) (p : B →ₗ[K] A) :
    LieSubalgebra K (End K (A × B)) where
  carrier := {d | ∃ (a : End K A) (b : End K B), d = a.prodMap b ∧
    (∀ v ∈ W, a.comp v - v.comp b ∈ W) ∧ a.comp p - p.comp b ∈ W}
  zero_mem' := ⟨0,0,rfl,by simp,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl,h,hp⟩ ⟨c,d,rfl,h',hp'⟩
    refine ⟨a+c,b+d,rfl,?_,?_⟩
    · intro v hv
      rw [LinearMap.add_comp,LinearMap.comp_add,add_sub_add_comm]
      exact W.add_mem (h v hv) (h' v hv)
    · rw [LinearMap.add_comp,LinearMap.comp_add,add_sub_add_comm]
      exact W.add_mem hp hp'
  smul_mem' := by
    rintro t _ ⟨a,b,rfl,h,hp⟩
    refine ⟨t • a,t • b,rfl,?_,?_⟩
    · intro v hv
      rw [LinearMap.smul_comp,LinearMap.comp_smul,← smul_sub]
      exact W.smul_mem _ (h v hv)
    · rw [LinearMap.smul_comp,LinearMap.comp_smul,← smul_sub]
      exact W.smul_mem _ hp
  lie_mem' := by
    rintro _ _ ⟨a,b,rfl,h,hp⟩ ⟨c,d,rfl,h',hp'⟩
    exact ⟨⁅a,c⁆,⁅b,d⁆,rfl,
      fun v hv => bracket_mem W a c b d h h' v (h v hv) (h' v hv),
      bracket_mem W a c b d h h' p hp hp'⟩


variable [CharZero K] [FiniteDimensional K A] [FiniteDimensional K B]

theorem fixed_block (W : Submodule K (B →ₗ[K] A)) (p : B →ₗ[K] A)
    (h : Clean (Algebra.adjoin K (Block W p : Set (End K (A × B))))) :
    ∃ v : B →ₗ[K] A, v - p ∈ W ∧ ∀ (a : End K A) (b : End K B),
      (∀ w ∈ W, a.comp w - w.comp b ∈ W) → a.comp p - p.comp b ∈ W →
      a.comp v = v.comp b := by
  let L := Block W p
  let ρ := (ad K (End K (A × B))).comp L.incl
  have hz : ∀ z ∈ center K L, (ρ z).IsSemisimple :=
    fun z hz => ad_isSemisimple_of_isSemisimple (h.central_ss z hz)
  have hw : ∀ x : L, ∀ w ∈ W.map upper, ρ x w ∈ W.map upper := by
    rintro ⟨_,a,b,rfl,hw,_⟩ _ ⟨u,hu,rfl⟩
    exact ⟨_,hw u hu,(upper_comm a b u).symm⟩
  have hp : ∀ x : L, ρ x (upper p) ∈ W.map upper := by
    rintro ⟨_,a,b,rfl,_,hp⟩
    exact ⟨_,hp,(upper_comm a b p).symm⟩
  obtain ⟨t,⟨u,hu,he⟩,ht⟩ := h.affine ρ hz (W.map upper) (upper p) hw hp
  refine ⟨u+p,by simpa using hu,?_⟩
  intro a b ha hb
  have e : upper (u+p) = t := by rw [map_add,he,sub_add_cancel]
  apply sub_eq_zero.mp
  apply upper_inj
  rw [map_zero, ← upper_comm,e]
  exact ht ⟨a.prodMap b,a,b,rfl,ha,hb⟩

end IET.Split
end
