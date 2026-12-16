module

public import NilBohr.HKMVertical

/-!
# The top degree vertical cube criterion

The kernel of the signed sum on coefficient configurations is generated
by configurations repeating in one direction. This gives an exact test
for preservation of cubes under vertical modifications.
-/

@[expose] public section

namespace NilBohr.HKM

open Set Function FiberRecurrence Face

variable {X A : Type} {n d : ℕ}

theorem lo_stack (u v : V n X) : lo (stack u v) = u :=
  (Prod.mk.inj (layers_stack u v)).1

theorem hi_stack (u v : V n X) : hi (stack u v) = v :=
  (Prod.mk.inj (layers_stack u v)).2

theorem Repeats.stack (a : V n A) : Repeats 0 (HKM.stack a a) := by
  intro s
  have he : tailSet (s.erase 0) = tailSet s := by
    ext j
    simp [tailSet]
  simp [HKM.stack,he]

theorem Repeats.succ {i : Fin n} {a b : V n A} (ha : Repeats i a) (hb : Repeats i b) :
    Repeats i.succ (HKM.stack a b) := by
  intro s
  have he : tailSet (s.erase i.succ) = (tailSet s).erase i := by
    ext j
    simp [tailSet]
  by_cases h : 0 ∈ s
  · simp [HKM.stack,he,h,(Fin.succ_ne_zero i).symm,hb (tailSet s)]
  · simp [HKM.stack,he,h,ha (tailSet s)]

theorem Repeats.reindex {i : Fin n} {β : V n A} (h : Repeats i β)
    (σ : Equiv.Perm (Fin n)) : Repeats (σ.symm i) (β ∘ HKM.reindex σ) := by
  intro s
  have he : HKM.reindex σ (s.erase (σ.symm i)) = (HKM.reindex σ s).erase i := by
    ext j
    simp [HKM.reindex]
  exact (h _).trans (congrArg β he.symm)

variable [AddCommGroup A]

/-- A signed sum of coefficients. -/
def signed (β : V n A) : A := alternating n id β

theorem signed_layers (β : V (n+1) A) : signed β = signed (hi β) - signed (lo β) := rfl

theorem signed_stack (a b : V n A) : signed (stack a b) = signed b - signed a := by
  rw [signed_layers,hi_stack,lo_stack]

theorem signed_comp (v : V n X) (f : X → A) : signed (f ∘ v) = alternating n f v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [signed_layers,alternating]
    exact congrArg₂ (· - ·) (ih (hi v)) (ih (lo v))

theorem signed_add (a b : V n A) : signed (a+b) = signed a + signed b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [signed_layers,signed_layers a,signed_layers b]
    change signed (hi a + hi b) - signed (lo a + lo b) = _
    rw [ih,ih]
    abel

theorem signed_zero : signed (0 : V n A) = 0 := by
  have h := signed_add (0 : V n A) 0
  simpa using h

theorem signed_sub (a b : V n A) : signed (a-b) = signed a - signed b := by
  rw [eq_sub_iff_add_eq,← signed_add,sub_add_cancel]

theorem signed_neg (a : V n A) : signed (-a) = -signed a := by
  simpa [signed_zero] using signed_sub 0 a

theorem signed_repeat {i : Fin n} {β : V n A} (h : Repeats i β) : signed β = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [signed_layers]
    cases i using Fin.cases with
    | zero =>
      have he : hi β = lo β := by
        funext s
        simpa [lo,hi] using h (insert 0 (s.map (Fin.succEmb n)))
      rw [he,sub_self]
    | succ i =>
      have hlo : Repeats i (lo β) := by
        intro s
        have he : (s.map (Fin.succEmb n)).erase i.succ = (s.erase i).map (Fin.succEmb n) := by
          ext j
          cases j using Fin.cases <;> simp
        exact (h _).trans (congrArg β he)
      have hhi : Repeats i (hi β) := by
        intro s
        have he : (insert 0 (s.map (Fin.succEmb n))).erase i.succ =
            insert 0 ((s.erase i).map (Fin.succEmb n)) := by
          ext j
          cases j using Fin.cases
          · simp [(Fin.succ_ne_zero i).symm]
          · simp
        exact (h _).trans (congrArg β he)
      rw [ih hlo,ih hhi,sub_self]

theorem lift_delta (a : A) :
    stack (0 : V n A) (delta Finset.univ a) = delta Finset.univ a := by
  funext s
  by_cases h : 0 ∈ s <;> simp [stack,delta,eq_top s,h]

/-- Eliminate one lower face, then recurse on the upper face. -/
theorem decompose (P : V n A → Prop) (hzero : P 0)
    (hadd : ∀ β γ, P β → P γ → P (β+γ))
    (hrep : ∀ i β, Repeats i β → P β) (β : V n A) :
    P (β - delta Finset.univ (signed β)) := by
  induction n with
  | zero =>
    have he : β = delta Finset.univ (signed β) := by
      funext s
      have h : s = (Finset.univ : Vertex 0) := Subsingleton.elim _ _
      simp [delta,h,signed,alternating]
    exact (sub_eq_zero.mpr he).symm ▸ hzero
  | succ n ih =>
    let L := fun u : V n A => stack 0 u
    have hL : L 0 = 0 := by funext s; simp [L,stack]
    have hLadd (a b) : L (a+b) = L a + L b := by
      funext s
      by_cases h : 0 ∈ s <;> simp [L,stack,h]
    have hg : P (L (hi β - lo β - delta Finset.univ (signed (hi β - lo β)))) := by
      refine ih (fun u => P (L u)) (hL.symm ▸ hzero)
        (fun a b ha hb => (hLadd a b).symm ▸ hadd _ _ ha hb) ?_ _
      exact fun i a ha => hrep i.succ _ (Repeats.succ (fun _ => rfl) ha)
    have he : β - delta Finset.univ (signed β) = stack (lo β) (lo β) +
        L (hi β - lo β - delta Finset.univ (signed (hi β - lo β))) := by
      rw [signed_sub,← signed_layers,← lift_delta (n := n)]
      apply layers_injective
      apply Prod.ext
      · change lo β - lo (stack _ _) = lo (stack _ _) + lo (L _)
        simp [L,lo_stack]
      · change hi β - hi (stack _ _) = hi (stack _ _) + hi (L _)
        simp only [L,hi_stack]
        abel
    rw [he]
    exact hadd _ _ (hrep 0 _ (Repeats.stack _)) hg


theorem signed_delta (a : A) : signed (delta (Finset.univ : Vertex n) a) = a := by
  induction n with
  | zero =>
    change delta (Finset.univ : Vertex 0) a ∅ = a
    simp [delta]
  | succ n ih =>
    rw [← lift_delta, signed_stack,signed_zero,ih,sub_zero]

theorem signed_reindex (σ : Equiv.Perm (Fin n)) (β : V n A) :
    signed (β ∘ reindex σ) = signed β := by
  have he : signed ((β - delta Finset.univ (signed β)) ∘ reindex σ) = 0 := by
    apply decompose (fun u => signed (u ∘ reindex σ) = 0)
    · exact signed_zero
    · intro a b ha hb
      change signed (a ∘ reindex σ + b ∘ reindex σ) = 0
      rw [signed_add,ha,hb,zero_add]
    · exact fun _ _ h => signed_repeat (h.reindex σ)
  have hdelta : delta Finset.univ (signed β) ∘ reindex σ =
      delta Finset.univ (signed β) := by
    funext s
    have hiff : reindex σ s = Finset.univ ↔ s = Finset.univ := by
      constructor
      · intro hh
        apply Finset.eq_univ_of_forall
        intro i
        have h : σ i ∈ reindex σ s := hh.symm ▸ Finset.mem_univ _
        simpa [reindex] using h
      · rintro rfl
        ext i
        simp [reindex]
    simp [delta,hiff]
  change signed (β ∘ reindex σ - delta Finset.univ (signed β) ∘ reindex σ) = 0 at he
  rwa [signed_sub,hdelta,signed_delta,sub_eq_zero] at he

variable [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    {T : X ≃ₜ X} {H : FiniteOrder T d}

theorem modify_signed (β : V (d+1) (FiberGroup H)) (hb : signed β = 0) :
    MapsTo (modify β) (Q T (Fin (d+1))) (Q T (Fin (d+1))) := by
  have hδ : delta (Finset.univ : Vertex (d+1)) (signed β) = 0 := by
    funext s
    simp [delta,hb]
  have h : MapsTo (modify (β - delta Finset.univ (signed β)))
      (Q T (Fin (d+1))) (Q T (Fin (d+1))) :=
    decompose (fun u => MapsTo (modify u) (Q T (Fin (d+1))) (Q T (Fin (d+1))))
      (fun _ hv => hv) (fun _ _ ha hb _ hv => ha (hb hv))
      (fun i _ hi => modify_repeats i hi) β
  rwa [hδ,sub_zero] at h

/-- The abelian structure-group criterion for vertical perturbations
of a cube one dimension above the order. -/
theorem modify_iff (β : V (d+1) (FiberGroup H)) (v : V (d+1) X)
    (hv : v ∈ Q T (Fin (d+1))) :
    modify β v ∈ Q T (Fin (d+1)) ↔ signed β = 0 := by
  refine ⟨fun h => ?_,fun hb => modify_signed _ hb hv⟩
  let γ := delta (Finset.univ : Vertex (d+1)) (signed β)
  have he : signed (γ - β) = 0 := by rw [signed_sub,signed_delta,sub_self]
  have hq : modify γ v ∈ Q T (Fin (d+1)) := by
    have hq := modify_signed (γ-β) he h
    rwa [← modify_add,sub_add_cancel] at hq
  have hu : modify γ v = v := by
    apply unique H.minimal H.order _ _ hq hv
    intro s hs
    simp [modify,γ,delta,hs,act_zero]
  have hx := congrFun hu Finset.univ
  change act (γ Finset.univ) (v Finset.univ) = act (0 : FiberGroup H) (v Finset.univ) at hx
  simpa [γ,delta] using act_free hx

end NilBohr.HKM
