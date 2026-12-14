module

public import NilBohr.FaceRelation

/-!
# Passage from a quotient to systems of finite order

Suppose a factor identifies every pair witnessed by a cube with just
one exceptional vertex. We prove that no such exceptional pair remains
in the factor. A lifted cube is successively made constant on the
lower faces. Distality keeps the two projected values apart throughout.
Compare the lifting argument of Shao and Ye, arXiv:1007.0189, §6.
-/

@[expose] public section

namespace NilBohr.Face

open Function Set FiberRecurrence

variable {n : ℕ} {X Y : Type} [TopologicalSpace X]

/-- Reflect all axes to exchange the empty vertex and the full vertex. -/
theorem reflect_Q (T : X ≃ₜ X) (v : V n X) (hv : v ∈ Q T (Fin n)) :
    (fun s : Finset (Fin n) => v sᶜ) ∈ Q T (Fin n) := by
  let f := fun a : V n X => fun s : Finset (Fin n) => a sᶜ
  have hc : Continuous f := continuous_pi fun _ => continuous_apply _
  refine MapsTo.closure ?_ hc hv
  rintro _ ⟨w,x,rfl⟩
  refine ⟨-w, (T ^ (∑ i, w i)) x, ?_⟩
  funext s
  change (T ^ (∑ i ∈ sᶜ, w i)) x = (T ^ (∑ i ∈ s, -w i)) ((T ^ (∑ i, w i)) x)
  rw [zpow_zpow_apply, Finset.sum_neg_distrib, ← Finset.sum_add_sum_compl s w,
    neg_add_cancel_left]

def eraseFace (i : Fin n) (v : V n X) : V n X := fun s => v (s.erase i)

def eraseWeight (i : Fin n) (w : Fin n → ℤ) := fun j => if j = i then 0 else w j

theorem eraseWeight_eq (i : Fin n) (w : Fin n → ℤ) (s : Finset (Fin n)) :
    (∑ j ∈ s, eraseWeight i w j) = ∑ j ∈ s.erase i, w j := by
  rw [← Finset.sum_erase s (show eraseWeight i w i = 0 by simp [eraseWeight])]
  exact Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.mem_erase.mp hj).1

theorem erase_Q (T : X ≃ₜ X) (i : Fin n) :
    MapsTo (eraseFace i) (Q T (Fin n)) (Q T (Fin n)) := by
  have hc : Continuous (eraseFace i : V n X → V n X) :=
    continuous_pi fun _ => continuous_apply _
  apply MapsTo.closure _ hc
  rintro _ ⟨w,x,rfl⟩
  refine ⟨eraseWeight i w, x, ?_⟩
  funext s
  change (T ^ (∑ j ∈ s.erase i, w j)) x = (T ^ (∑ j ∈ s, eraseWeight i w j)) x
  rw [eraseWeight_eq]

variable [CompactSpace X] [T2Space X]

/-- Using only directions other than i, move a cube to one whose whole
lower i-face is the constant x. -/
theorem collapse (T : X ≃ₜ X) (hm : ForwardMinimal T)
    (i : Fin n) (v : V n X) (hv : v ∈ Q T (Fin n)) (x : X) (hx : v ∅ = x) :
    ∃ u ∈ Q T (Fin n), (∀ s : Finset (Fin n), u (s.erase i) = x) ∧
      u ∈ closure {z : V n X | ∃ w : Fin n → ℤ, w i = 0 ∧ z = face T w v} := by
  let K := closure {z : V n X | ∃ w : Fin n → ℤ, w i = 0 ∧ z = face T w v}
  have hc : IsClosed K := isClosed_closure
  have hvK : v ∈ K := subset_closure ⟨0,rfl,(face_zero T v).symm⟩
  have hQ : K ⊆ Q T (Fin n) := by
    apply closure_minimal _ isClosed_closure
    rintro _ ⟨w,_,rfl⟩
    exact face_Q T w hv
  have he : Continuous (eraseFace i : V n X → V n X) :=
    continuous_pi fun _ => continuous_apply _
  let B := closure (range fun w => face T w (eraseFace i v))
  have hB : (fun _ => x) ∈ B := by
    have hstab (w : Fin n → ℤ) : MapsTo (face T w) B B := by
      apply MapsTo.closure _ (face T _).continuous
      rintro _ ⟨a,rfl⟩
      exact ⟨w+a,(shift_add T _ _ _).symm⟩
    refine recover_constant T hm x B isClosed_closure hstab ?_ (eraseFace i v)
      (subset_closure ⟨0, face_zero T _⟩) (by simpa [eraseFace] using hx)
    apply closure_minimal _ isClosed_closure
    rintro _ ⟨w,rfl⟩
    exact face_Q T w (erase_Q T i hv)
  have him : (fun _ => x) ∈ eraseFace i '' K := by
    refine closure_minimal ?_ ((hc.isCompact.image he).isClosed.preimage he) hB
    rintro _ ⟨w,rfl⟩
    refine ⟨_,subset_closure ⟨eraseWeight i w, by simp [eraseWeight],rfl⟩,?_⟩
    funext s
    change (T ^ (∑ j ∈ s.erase i, eraseWeight i w j)) (v (s.erase i)) =
      (T ^ (∑ j ∈ s.erase i,w j)) (v ((s.erase i).erase i))
    rw [eraseWeight_eq, Finset.erase_idem]
  obtain ⟨u,hu,hue⟩ := him
  exact ⟨u, hQ hu, fun s => congrFun hue s, hu⟩

variable [TopologicalSpace Y] [T2Space Y]
    {T : X ≃ₜ X} {R : Y ≃ₜ Y} {π : X → Y}

/-- Push an exceptional projected vertex across one more axis, preserving
the separation of the two projected values. -/
theorem move_exception (hf : FactorMap T R π) (hm : ForwardMinimal T)
    (D : Set (Y × Y)) (hd : IsClosed D)
    (hs : ∀ a b, (a,b) ∈ D → (b,a) ∈ D)
    (ht : ∀ a b, (a,b) ∈ D → ∀ k : ℤ, ((R ^ k) a,(R ^ k) b) ∈ D)
    (i : Fin n) (A : Finset (Fin n)) (hi : i ∉ A)
    (v : V n X) (hv : v ∈ Q T (Fin n))
    (hbase : ∀ s, ¬ A ⊆ s → v s = v ∅)
    (c : Y) (hproj : ∀ s, s ≠ A → π (v s) = c)
    (he : (π (v A),c) ∈ D) :
    ∃ u ∈ Q T (Fin n), (∀ s, ¬ insert i A ⊆ s → u s = u ∅) ∧
      (∀ s, s ≠ insert i A → π (u s) = π (u ∅)) ∧ (π (u (insert i A)),π (u ∅)) ∈ D := by
  obtain ⟨u,hu,hu',hcl⟩ := collapse T hm i v hv _ rfl
  have h0 : u ∅ = v ∅ := by simpa using hu' ∅
  have htransfer (s : Finset (Fin n)) (C : Set (X × X)) (hc : IsClosed C)
      (hh : ∀ k : ℤ, ((T ^ k) (v s),(T ^ k) (v (s.erase i))) ∈ C) :
      (u s,u (s.erase i)) ∈ C := by
    refine closure_minimal (t := (fun z : V n X => (z s,z (s.erase i))) ⁻¹' C)
      ?_ (hc.preimage ((continuous_apply _).prodMk (continuous_apply _))) hcl
    rintro _ ⟨w,hw,rfl⟩
    change ((T ^ (∑ j ∈ s,w j)) (v s),(T ^ (∑ j ∈ s.erase i,w j)) (v (s.erase i))) ∈ C
    rw [Finset.sum_erase _ hw]
    exact hh _
  refine ⟨u,hu,?_,?_,?_⟩
  · intro s h
    rw [h0, ← hu' s]
    by_cases his : i ∈ s
    · have hh : ¬ A ⊆ s := fun hA => h (Finset.insert_subset his hA)
      have hh' : ¬ A ⊆ s.erase i := fun hA => hh (hA.trans (Finset.erase_subset _ _))
      exact htransfer s (diagonal X) isClosed_diagonal
        (fun k => congrArg (T ^ k) ((hbase _ hh).trans (hbase _ hh').symm))
    · rw [Finset.erase_eq_of_notMem his]
  · intro s h
    rw [h0, ← hu' s]
    by_cases his : i ∈ s
    · have hh : s ≠ A := fun h' => hi (h' ▸ his)
      have hh' : s.erase i ≠ A := fun h' =>
        h (by rw [← h', Finset.insert_erase his])
      refine htransfer s {z | π z.1 = π z.2}
        (isClosed_eq (hf.cont.comp continuous_fst) (hf.cont.comp continuous_snd)) ?_
      intro k
      change π ((T ^ k) (v s)) = π ((T ^ k) (v (s.erase i)))
      rw [semiconj_zpow hf.intertwine, semiconj_zpow hf.intertwine, hproj _ hh, hproj _ hh']
    · rw [Finset.erase_eq_of_notMem his]
  · rw [h0, ← hu' (insert i A)]
    refine htransfer _ ((fun z => (π z.1,π z.2)) ⁻¹' D)
      (hd.preimage ((hf.cont.comp continuous_fst).prodMk (hf.cont.comp continuous_snd))) ?_
    intro k
    change (π ((T ^ k) (v (insert i A))),π ((T ^ k) (v ((insert i A).erase i)))) ∈ D
    have hh : insert i A ≠ A := fun h => hi (h ▸ Finset.mem_insert_self i A)
    rw [Finset.erase_insert hi, semiconj_zpow hf.intertwine, semiconj_zpow hf.intertwine,
      hproj _ hh]
    exact ht _ _ (hs _ _ he) k

omit [T2Space X] in
theorem lift_cube (hf : FactorMap T R π) (v : V n Y) (hv : v ∈ Q R (Fin n)) :
    ∃ u ∈ Q T (Fin n), ∀ s, π (u s) = v s := by
  let f := fun z : V n X => fun s => π (z s)
  have hc : Continuous f := continuous_pi fun s => hf.cont.comp (continuous_apply s)
  have hh : v ∈ f '' Q T (Fin n) := by
    refine closure_minimal ?_ (isClosed_closure.isCompact.image hc).isClosed hv
    rintro _ ⟨w,y,rfl⟩
    obtain ⟨x,rfl⟩ := hf.onto y
    exact ⟨_,face_Q T w (constant_Q T x),funext fun _ => semiconj_zpow hf.intertwine _ _⟩
  obtain ⟨u,hu,rfl⟩ := hh
  exact ⟨u,hu,fun _ => rfl⟩

theorem quotient_order (hf : FactorMap T R π) (hm : ForwardMinimal T)
    (h : ∀ x y, Rel T (n+1) x y → π x = π y)
    (x y : Y) (he : Rel R (n+1) x y) : x = y := by
  by_contra hne
  obtain ⟨a,rfl⟩ := hf.onto x
  obtain ⟨b,rfl⟩ := hf.onto y
  obtain ⟨D,hd,hab,hdis,hs,ht⟩ := disjoint_pair hf h a b hne
  obtain ⟨v,hv,hvπ⟩ := lift_cube hf _ he
  let F := fun A : Finset (Fin (n+1)) => ∃ u ∈ Q T (Fin (n+1)),
    (∀ s, ¬ A ⊆ s → u s = u ∅) ∧
    ∃ c, (∀ s, s ≠ A → π (u s) = c) ∧ (π (u A),c) ∈ D
  have hex (A : Finset (Fin (n+1))) : F A := by
    induction A using Finset.induction_on with
    | empty =>
      -- For the first axis we start directly at the exceptional empty vertex.
      refine ⟨v,hv,by simp,π b,?_,?_⟩
      · intro s hs'
        simp [hvπ,cut,hs']
      · simpa [hvπ,cut] using (show (π a,π b) ∈ D from hab)
    | @insert i A hi ih =>
      obtain ⟨u,hu,hbase,c,hproj,he'⟩ := ih
      obtain ⟨r,hr,hrb,hrp,hre⟩ := move_exception hf hm D hd hs ht i A hi u hu hbase c hproj he'
      exact ⟨r,hr,hrb,_,hrp,hre⟩
  obtain ⟨u,hu,hbase,c,hproj,he'⟩ := hex Finset.univ
  have h0 : (∅ : Finset (Fin (n+1))) ≠ Finset.univ := Finset.univ_nonempty.ne_empty.symm
  have hc := hproj ∅ h0
  subst c
  have hrel : Rel T (n+1) (u Finset.univ) (u ∅) := by
    have hh : cut (n+1) (u Finset.univ) (u ∅) = fun s : Finset (Fin (n+1)) => u sᶜ := by
      funext s
      by_cases h0 : s = ∅
      · simp [cut,h0]
      · have hsub : ¬ Finset.univ ⊆ sᶜ := by
          obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr h0
          exact fun h => (Finset.mem_compl.mp (h (Finset.mem_univ i))) hi
        simp [cut,h0,hbase _ hsub]
    unfold Rel
    rw [hh]
    exact reflect_Q T _ hu
  rw [h _ _ hrel] at he'
  exact hdis _ he'

end NilBohr.Face
