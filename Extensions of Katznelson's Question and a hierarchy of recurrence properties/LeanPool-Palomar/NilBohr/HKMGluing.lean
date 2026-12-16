module

public import NilBohr.HKMNilspace

/-!
# Gluing of dynamical cubes

Writing a cube as two layers gives a relation on pairs of cubes. The
relation is closed under applying the same cube motions to both layers,
and under independent diagonal translations of the individual layers.
For a distal system we use an inverse in the enveloping semigroup to glue
two cubes sharing a layer.
-/

@[expose] public section

namespace NilBohr.HKM

open Set Function FiberRecurrence Face

variable {X : Type} [TopologicalSpace X] {n : ℕ}

def Adjacent (T : X ≃ₜ X) (a b : V n X) : Prop :=
  (a,b) ∈ layers '' Q T (Fin (n+1))

theorem Adjacent.move {T : X ≃ₜ X} {a b : V n X} (hab : Adjacent T a b)
    (w : Fin n → ℤ) (r s : ℤ) :
    Adjacent T (diag T r (face T w a)) (diag T s (face T w b)) := by
  obtain ⟨v,hv,he⟩ := hab
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  refine ⟨_,diag_Q T r (face_Q T (Fin.cons (s-r) w) hv),?_⟩
  apply Prod.ext
  · change diag T r (lo (face T (Fin.cons (s-r) w) v)) = diag T r (face T w (lo v))
    simp [lo_face]
  · change diag T r (hi (face T (Fin.cons (s-r) w) v)) = diag T s (face T w (hi v))
    simp only [hi_face,Fin.cons_zero,Fin.cons_succ]
    funext t
    change (T ^ r) ((T ^ (s-r)) (face T w (hi v) t)) = (T ^ s) (face T w (hi v) t)
    rw [zpow_zpow_apply,add_sub_cancel]

theorem Adjacent.swap {T : X ≃ₜ X} {a b : V n X} (hab : Adjacent T a b) :
    Adjacent T b a := by
  obtain ⟨v,hv,he⟩ := hab
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  let flip := fun s : Vertex (n+1) =>
    if 0 ∈ s then s.erase 0 else insert 0 s
  have hf : CubeMap flip := by
    intro w
    refine ⟨w 0,fun i => w i + if (0 : Fin (n+1)) = i then -2 * w 0 else 0,?_⟩
    intro s
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq]
    by_cases h : 0 ∈ s
    · simp only [flip,h,↓reduceIte]
      have hh := Finset.add_sum_erase s w h
      omega
    · simp [flip,h]
  refine ⟨_,map_cube T hf hv,?_⟩
  apply Prod.ext <;> funext s <;> simp [layers,lo,hi,flip]

theorem adjacent_self {T : X ≃ₜ X} {v : V n X} (h : v ∈ Q T (Fin n)) :
    Adjacent T v v := by
  let drop := fun s : Vertex (n+1) => Finset.univ.filter (fun i : Fin n => i.succ ∈ s)
  have hd : CubeMap drop := by
    intro w
    refine ⟨0,(Fin.cons 0 w : Fin (n+1) → ℤ),?_⟩
    intro s
    have he : (drop s).map (Fin.succEmb n) = s.erase 0 := by
      ext i
      cases i using Fin.cases <;> simp [drop]
    rw [zero_add,← Finset.sum_erase s (show (Fin.cons 0 w : Fin (n+1) → ℤ) 0 = 0 by simp),← he,
      Finset.sum_map]
    simp
  refine ⟨_,map_cube T hd h,?_⟩
  have hh (s : Finset (Fin n)) : drop (insert 0 (s.map (Fin.succEmb n))) = s := by
    ext i
    simp [drop]
  have hl (s : Finset (Fin n)) : drop (s.map (Fin.succEmb n)) = s := by
    ext i
    simp [drop]
  exact Prod.ext (funext fun s => congrArg v (hl s)) (funext fun s => congrArg v (hh s))

variable [CompactSpace X] [T2Space X]

theorem adjacent_closed (T : X ≃ₜ X) :
    IsClosed {p : V n X × V n X | Adjacent T p.1 p.2} :=
  (isClosed_closure.isCompact.image layers_cont).isClosed

private def allPowers (n : ℕ) : Set (Vertex n → ℤ) :=
  {k | ∃ m : ℤ, ∃ w : Fin n → ℤ, ∀ s, k s = m + ∑ i ∈ s, w i}

private theorem allPowers_add (n : ℕ) :
    ∀ a ∈ allPowers n, ∀ b ∈ allPowers n, a+b ∈ allPowers n := by
  rintro a ⟨m,w,hw⟩ b ⟨k,v,hv⟩
  refine ⟨m+k,w+v,?_⟩
  intro s
  simp only [Pi.add_apply,hw,hv,Finset.sum_add_distrib]
  omega

private theorem map_pair {T : X ≃ₜ X} {p : V n X → V n X}
    (hp : p ∈ envelope T (allPowers n)) (a b : V n X) (hab : Adjacent T a b) :
    Adjacent T (p a) (p b) := by
  let f := fun q : V n X → V n X => (q a,q b)
  have hc : Continuous f := (continuous_apply _).prodMk (continuous_apply _)
  refine closure_minimal (t := f ⁻¹' {z | Adjacent T z.1 z.2}) ?_
    ((adjacent_closed T).preimage hc) hp
  rintro _ ⟨k,⟨m,w,hw⟩,rfl⟩
  have he (z : V n X) : skew T k z = diag T m (face T w z) := by
    funext s
    change (T ^ k s) (z s) = (T ^ m) ((T ^ (∑ i ∈ s,w i)) (z s))
    rw [hw,zpow_zpow_apply]
  change Adjacent T (skew T k a) (skew T k b)
  rw [he,he]
  exact hab.move w m m

/-- Every adjacent pair is obtained by evaluating a pointwise limit of
simultaneous cube motions, with independent diagonal offsets. -/
private theorem pair_motion {T : X ≃ₜ X} (hm : ForwardMinimal T)
    (x : X) {a b : V n X} (hab : Adjacent T a b) :
    ∃ p q : V n X → V n X, q ∈ envelope T (allPowers n) ∧
      p (fun _ => x) = a ∧ q (fun _ => x) = b ∧
      ∀ c d, Adjacent T c d → Adjacent T (p c) (q d) := by
  let F := V n X → V n X
  let B := {z : F × F | z.2 ∈ envelope T (allPowers n) ∧
    ∀ c d, Adjacent T c d → Adjacent T (z.1 c) (z.2 d)}
  have hc : IsClosed B := (isClosed_closure.preimage continuous_snd).inter
    (forall_closed fun c => forall_closed fun d => forall_closed fun _ =>
      (adjacent_closed T).preimage (((continuous_apply c).comp continuous_fst).prodMk
        ((continuous_apply d).comp continuous_snd)))
  let ev := fun z : F × F => (z.1 (fun _ => x),z.2 (fun _ => x))
  have he : Continuous ev := ((continuous_apply _).comp continuous_fst).prodMk
    ((continuous_apply _).comp continuous_snd)
  have hp : IsClosed (ev '' B) := (hc.isCompact.image he).isClosed
  have hmem : (a,b) ∈ ev '' B := by
    obtain ⟨v,hv,heq⟩ := hab
    rw [← heq]
    refine closure_minimal (t := layers ⁻¹' (ev '' B)) ?_ (hp.preimage layers_cont) hv
    rintro _ ⟨w,y,rfl⟩
    let f : X → V (n+1) X := fun u => face T w (fun _ => u)
    have hf : Continuous f := (face T w).continuous.comp (continuous_pi fun _ => continuous_id)
    refine minimal_image_subset hm f hf (layers ⁻¹' (ev '' B))
      (hp.preimage layers_cont) x ?_ y
    intro m
    let v' := fun i : Fin n => w i.succ
    let p := fun z : V n X => diag T m (face T v' z)
    let q := fun z : V n X => diag T (w 0 + m) (face T v' z)
    refine ⟨(p,q),⟨?_,fun c d h => h.move v' _ _⟩,?_⟩
    · let k := fun s : Vertex n => (w 0 + m) + ∑ i ∈ s, v' i
      refine subset_closure ⟨k,⟨_,v',fun _ => rfl⟩,?_⟩
      exact funext fun z => funext fun s =>
        (zpow_zpow_apply T (w 0 + m) (∑ i ∈ s, v' i) (z s)).symm
    · apply Prod.ext
      · change diag T m (face T v' (fun _ => x)) = lo (face T w (fun _ => T^[m] x))
        rw [lo_face,diag_comm]
        exact congrArg (face T v') (funext fun _ => FiberRecurrence.zpow_iterate T m x)
      · change diag T (w 0 + m) (face T v' (fun _ => x)) = hi (face T w (fun _ => T^[m] x))
        rw [hi_face]
        have hh : (fun _ : Vertex n => T^[m] x) = diag T m (fun _ => x) :=
          funext fun _ => (FiberRecurrence.zpow_iterate T m x).symm
        unfold hi
        rw [hh,← diag_comm]
        exact funext fun _ => (zpow_zpow_apply T (w 0) _ _).symm
  obtain ⟨⟨p,q⟩,⟨hq,hpq⟩,heq⟩ := hmem
  exact ⟨p,q,hq,(Prod.mk.inj heq).1,(Prod.mk.inj heq).2,hpq⟩

/-- Two cubes agreeing on a common layer can be concatenated. -/
theorem Adjacent.glue {T : X ≃ₜ X} (hm : ForwardMinimal T) (hd : Distal T)
    {a b c : V n X} (hab : Adjacent T a b) (hbc : Adjacent T b c) :
    Adjacent T a c := by
  obtain ⟨p,q,hq,ha,hb,hpq⟩ := pair_motion hm (a ∅) hab
  obtain ⟨r,hr,hrq,hqr⟩ := hd.inverse (allPowers_add n) hq
  have hrb : r b = fun _ => a ∅ := by
    rw [← hb]
    exact congrFun hrq _
  have h := hpq _ _ (map_pair hr b c hbc)
  rwa [hrb,ha,show q (r c) = c from congrFun hqr c] at h

end NilBohr.HKM
