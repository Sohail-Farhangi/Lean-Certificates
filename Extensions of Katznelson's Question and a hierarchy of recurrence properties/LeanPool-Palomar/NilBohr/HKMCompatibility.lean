module

public import NilBohr.HKMHomogeneous

/-!
# Compatibility with fixed Lie tower factors

A motion all of whose powers are small fixes any prescribed Lie tower
factor. The top-group displacement along its orbit has vanishing
high differences. Repeated differencing and the no-small-subgroups
property force it to be constant.
-/

@[expose] public section

namespace NilBohr.HKM

open Set Function FiberRecurrence Face Topology Filter TopologicalSpace Motions

variable {A : Type} [AddCommGroup A] {m d : ℕ}

def progression (w : Fin m → ℕ) (n : ℕ) : V m ℕ := fun s => n + ∑ i ∈ s, w i

theorem delta_progression (f : ℕ → A) (w : Fin m → ℕ) (n : ℕ) :
    (fun s => f (n + 1 + ∑ i ∈ s, w i) - f (n + ∑ i ∈ s, w i)) =
      hi (f ∘ progression (Fin.cons 1 w) n) - lo (f ∘ progression (Fin.cons 1 w) n) := by
  funext s
  simp [hi,lo,progression,Finset.sum_map,add_assoc]

theorem difference_reduction (f : ℕ → A)
    (h : ∀ w : Fin (m+1) → ℕ, ∀ n, signed (f ∘ progression w n) = 0) :
    ∀ w : Fin m → ℕ, ∀ n, signed ((fun i => f (i+1) - f i) ∘ progression w n) = 0 := by
  intro w n
  have he : (fun i => f (i+1) - f i) ∘ progression w n =
      fun s => f (n + 1 + ∑ i ∈ s, w i) - f (n + ∑ i ∈ s, w i) := by
    funext s
    simp [progression,add_right_comm]
  rw [he,delta_progression,signed_sub,← signed_layers,h]

theorem small_polynomial [TopologicalSpace A] [IsTopologicalAddGroup A]
    {ι : Type} [Fintype ι] (L : LocalChart A ι) (m : ℕ) :
    ∃ W ∈ 𝓝 (0 : A), ∀ f : ℕ → A, (∀ n, f n ∈ W) →
      (∀ w : Fin m → ℕ, ∀ n, signed (f ∘ progression w n) = 0) → ∀ n, f n = f 0 := by
  induction m with
  | zero =>
    refine ⟨univ,univ_mem,?_⟩
    intro f _ h n
    have hzero (n) : f n = 0 := by
      simpa [signed,alternating,progression] using h 0 n
    rw [hzero,hzero]
  | succ m ih =>
    obtain ⟨D,hD,h⟩ := ih
    obtain ⟨E,hE,hsmall⟩ := L.nss
    have hs : (fun p : A × A => p.1-p.2) ⁻¹' (D ∩ E) ∈ 𝓝 (0,0) :=
      (continuous_fst.sub continuous_snd).continuousAt.preimage_mem_nhds (by
        simpa using inter_mem hD hE)
    obtain ⟨U,hU,V,hV,hsub⟩ := mem_nhds_prod_iff.mp hs
    refine ⟨_,inter_mem hU hV,?_⟩
    intro f hf he n
    have hdiff (a b) : f a - f b ∈ D ∩ E :=
      hsub (show (f a,f b) ∈ U ×ˢ V from ⟨(hf a).1,(hf b).2⟩)
    let b := f 1 - f 0
    have hstep : ∀ j, f (j+1) - f j = b := h (fun j => f (j+1) - f j)
      (fun j => (hdiff _ _).1) (difference_reduction f he)
    have hpow (j : ℕ) : f j - f 0 = j • b := by
      induction j with
      | zero => simp
      | succ j hj =>
        rw [succ_nsmul,← hj,← hstep j]
        abel
    have hb : b = 0 := hsmall _ (fun j => by rw [← hpow]; exact (hdiff _ _).2)
    rw [← sub_eq_zero,hpow,hb,smul_zero]

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
    [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] [Nonempty Y]
    {T : X ≃ₜ X} {H : FiniteOrder T d} {R : Y ≃ₜ Y} {π : X → Y} {J : FiniteOrder R m}

omit [Nonempty X] in
theorem powers_cube (g : Motions H) (x : X) (w : Fin m → ℕ) (n : ℕ) :
    (fun k => (g ^ k) x) ∘ progression w n ∈ Q T (Fin m) := by
  have h (F : Finset (Fin m)) :
      (fun s : Vertex m => (g ^ (n + ∑ i ∈ s ∩ F, w i)) x) ∈ Q T (Fin m) := by
    induction F using Finset.induction_on with
    | empty => simpa using (constant_Q (ι := Fin m) T ((g ^ n) x))
    | @insert i F hi ih =>
      have he : (fun s : Vertex m => (g ^ (n + ∑ j ∈ s ∩ insert i F, w j)) x) =
          onFace (g ^ w i : Motions H) i true
            (fun s : Vertex m => (g ^ (n + ∑ j ∈ s ∩ F,w j)) x) := by
        funext s
        by_cases hs : i ∈ s
        · have hi' : s ∩ insert i F = insert i (s ∩ F) := by ext j; simp; grind
          simp only [onFace,hs,decide_true,↓reduceIte,hi',
            Finset.sum_insert (show i ∉ s ∩ F by simp [hi])]
          rw [add_left_comm, pow_add,Motions.mul_apply]
        · have hi' : s ∩ insert i F = s ∩ F := by ext j; simp; grind
          simp [onFace,hs,hi']
      rw [he]
      exact (g ^ w i : Motions H).test.layer H _ _ _ ih
  simpa [progression,Function.comp_def] using h Finset.univ


omit [Nonempty X] in
theorem factor_displacement (H : FiniteOrder T d) (hf : FactorMap T R π)
    (W : Set (FiberGroup J)) (hw : W ∈ 𝓝 0) :
    ∀ᶠ g : Motions H in 𝓝 1, ∀ x a, π (g x) = act a (π x) → a ∈ W := by
  obtain ⟨D,hD,hd,hnear⟩ := near_diagonal J W hw
  let j := fun p : Motions H × X => (π p.2,π (p.1 p.2))
  have hj : Continuous j := (hf.cont.comp continuous_snd).prodMk (hf.cont.comp eval_cont)
  have hsub : {(1 : Motions H)} ×ˢ univ ⊆ j ⁻¹' D := by
    rintro ⟨g,x⟩ ⟨(he : g = 1),_⟩
    subst g
    exact hd _
  obtain ⟨U,V,hU,_,hu,hv,h⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (hD.preimage hj) hsub
  filter_upwards [hU.mem_nhds (hu rfl)] with g hg
  intro x a he
  apply hnear (π x) (π x) a (hd _)
  rw [← he]
  exact h (show (g,x) ∈ U ×ˢ V from ⟨hg,hv trivial⟩)

omit [Nonempty X] in
theorem LieFiber.compatibility_step (h : LieFiber J) (H : FiniteOrder T d)
    (hf : FactorMap T R π) :
    ∃ U ∈ 𝓝 (1 : Motions H), ∀ g : Motions H, (∀ n : ℕ, g^n ∈ U) →
      ∀ x : X, (∀ n : ℕ, Face.Rel R m (π ((g^n) x)) (π x)) → π (g x) = π x := by
  obtain ⟨ι,_,⟨L⟩⟩ := h
  obtain ⟨W,hW,hsmall⟩ := small_polynomial L (m+1)
  refine ⟨_,factor_displacement H hf W hW,?_⟩
  intro g hg x hrel
  let b := fun n => Additive.ofMul (Vertical.move J (hrel n))
  have he (n : ℕ) : π ((g^n) x) = act (b n) (π x) := (Vertical.move_self J _).symm
  have hb (n : ℕ) : b n ∈ W := hg n x (b n) (he n)
  have hd (w : Fin (m+1) → ℕ) (n : ℕ) : signed (b ∘ progression w n) = 0 := by
    apply (modify_iff _ _ (constant_Q R (π x))).mp
    have heq : modify (b ∘ progression w n) (fun _ => π x) =
        π ∘ ((fun k => (g ^ k) x) ∘ progression w n) :=
      funext fun s => (he _).symm
    rw [heq]
    exact project_cube hf _ (powers_cube g x w n)
  have hx := he 1
  rw [hsmall b hb hd 1,← he 0,pow_zero,pow_one,Motions.one_apply] at hx
  exact hx

/-- The stabilizer of a fixed Lie tower factor contains every subgroup
of the motion group that is contained in a suitable neighborhood of 1.
The displayed version requires only nonnegative powers. -/
theorem LieTower.compatibility (h : LieTower J) (H : FiniteOrder T d) (hf : FactorMap T R π) :
    ∃ U ∈ 𝓝 (1 : Motions H), ∀ g : Motions H, (∀ n : ℕ, g^n ∈ U) → ∀ x, π (g x) = π x := by
  induction h generalizing X d with
  | @base Y _ _ _ _ R m J h hd =>
    obtain ⟨U,hU,h⟩ := h.compatibility_step H hf
    refine ⟨U,hU,fun g hg x => h g hg x ?_⟩
    intro n
    rw [hd]
    exact all_edges R J.minimal _
  | @step Y Z _ _ _ _ _ _ _ _ R S q m k J K P h _ _ ih =>
    have hp : FactorMap T S (q ∘ π) := ⟨P.cont.comp hf.cont,P.onto.comp hf.onto,
      fun x => (congrArg q (hf.intertwine x)).trans (P.intertwine (π x))⟩
    obtain ⟨U,hU,hfix⟩ := ih H hp
    obtain ⟨V,hV,hstep⟩ := h.compatibility_step H hf
    refine ⟨_,inter_mem hU hV,?_⟩
    intro g hg x
    apply hstep g (fun n => (hg n).2) x
    intro n
    apply (P.kernel _ _).mp
    exact hfix (g^n) (fun j => by rw [← pow_mul]; exact (hg _).1) x

end NilBohr.HKM
