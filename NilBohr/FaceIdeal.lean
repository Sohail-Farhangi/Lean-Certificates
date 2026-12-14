module

public import NilBohr.FacePairs

/-!
# A compact semigroup lemma for the face action

The gluing argument uses a generalized inverse in the pointwise closure
of a family of continuous actions. We use the action on the two layers of
a cube separately, so only the first projection needs to be idempotent.
See Shao and Ye, arXiv:1007.0189, Lemma 5.1.
-/

@[expose] public section

namespace NilBohr.Face

open Function Set FiberRecurrence

variable {Z : Type} [TopologicalSpace Z]

abbrev Maps (Z : Type) := (Z → Z) × (Z → Z)

def mul (p q : Maps Z) : Maps Z := (p.1 ∘ q.1, p.2 ∘ q.2)

omit [TopologicalSpace Z] in
theorem mul_assoc' (p q r : Maps Z) : mul (mul p q) r = mul p (mul q r) := rfl

theorem mul_cont (q : Maps Z) : Continuous (fun p => mul p q) :=
  Continuous.prodMk
    (continuous_pi fun z => (continuous_apply (q.1 z)).comp continuous_fst)
    (continuous_pi fun z => (continuous_apply (q.2 z)).comp continuous_snd)

variable [CompactSpace Z] [T2Space Z]

theorem ideal (G : Set (Maps Z)) (hne : G.Nonempty)
    (hc : ∀ p ∈ G, Continuous p.1 ∧ Continuous p.2)
    (hm : ∀ p ∈ G, ∀ q ∈ G, mul p q ∈ G) :
    ∃ L : Set (Maps Z), L.Nonempty ∧ IsClosed L ∧ L ⊆ closure G ∧
      (∀ p ∈ closure G, ∀ q ∈ L, mul p q ∈ L) ∧
      ∀ p ∈ L, ∃ q ∈ L, mul (mul q p) p = p ∧ ∀ r ∈ L, mul (mul r p) q = r := by
  let E := closure G
  have hE : ∀ p ∈ E, ∀ q ∈ E, mul p q ∈ E := by
    intro p hp q hq
    refine closure_minimal (t := (fun g => mul g q) ⁻¹' E) ?_
      (isClosed_closure.preimage (mul_cont q)) hp
    intro g hg
    have hh : Continuous (fun a => mul g a) :=
      Continuous.prodMk
        (continuous_pi fun z => (hc g hg).1.comp ((continuous_apply z).comp continuous_fst))
        (continuous_pi fun z => (hc g hg).2.comp ((continuous_apply z).comp continuous_snd))
    exact MapsTo.closure (show MapsTo (mul g) G G from fun _ ha => hm g hg _ ha) hh hq
  let S := {I : Set (Maps Z) | IsClosed I ∧ I.Nonempty ∧ ∀ p ∈ E, ∀ q ∈ I, mul p q ∈ I}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ I ∈ S, ∀ B ∈ c, I ⊆ B := by
    intro c hsub hchain hne'
    let : Nonempty c := hne'.coe_sort
    refine ⟨⋂₀ c, ⟨isClosed_sInter (fun _ ht => (hsub ht).1), ?_, ?_⟩,
      fun _ ht => sInter_subset_of_mem ht⟩
    · have hdir : DirectedOn (· ⊇ ·) c := by
        intro A hA B hB
        by_cases h : A = B
        · subst B
          exact ⟨A, hA, Subset.rfl, Subset.rfl⟩
        rcases hchain hA hB h with h | h
        · exact ⟨A, hA, Subset.rfl, h⟩
        · exact ⟨B, hB, h, Subset.rfl⟩
      exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        hdir (fun _ ht => (hsub ht).2.1)
        (fun _ ht => (hsub ht).1.isCompact) (fun _ ht => (hsub ht).1)
    · intro p hp q hq
      exact mem_sInter.mpr fun L hL => (hsub hL).2.2 p hp q (mem_sInter.mp hq L hL)
  obtain ⟨L, hLE, hL⟩ := zorn_superset_nonempty S hchain E ⟨isClosed_closure, hne.closure, hE⟩
  obtain ⟨hLc, hLn, hLm⟩ := hL.prop
  refine ⟨L, hLn, hLc, hLE, hLm, ?_⟩
  intro p hp
  have hLx (x) (hx : x ∈ L) : (fun a => mul a x) '' L = L := by
    refine hL.eq_of_subset ⟨(hLc.isCompact.image (mul_cont x)).isClosed, hLn.image _, ?_⟩ ?_
    · rintro g hg _ ⟨a, ha, rfl⟩
      exact ⟨_, hLm g hg a ha, rfl⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact hLm a (hLE ha) x hx
  have hLp := hLx p hp
  have hLpp : p ∈ (fun a => mul a p) '' L := hLp.symm ▸ hp
  obtain ⟨a, ha, hap⟩ := hLpp
  -- The left ideal L p equals L. Every element of L fixing p on the
  -- left fixes the whole L-orbit on the right after taking an idempotent.
  let F := {u ∈ L | mul u p = p}
  have hFc : IsClosed F := hLc.inter (isClosed_eq (mul_cont p) continuous_const)
  let : Semigroup (Maps Z) := { mul := mul, mul_assoc := mul_assoc' }
  obtain ⟨u, hu, huid⟩ := exists_idempotent_in_compact_subsemigroup mul_cont F ⟨a, ha, hap⟩
    hFc.isCompact (by
      intro u hu v hv
      refine ⟨hLm u (hLE hu.1) v hv.1, ?_⟩
      change mul (mul u v) p = p
      rw [mul_assoc', hv.2, hu.2])
  have habs (e) (he : e ∈ L) (heid : mul e e = e) (r) (hr : r ∈ L) : mul r e = r := by
    obtain ⟨c, _, hce⟩ := (show r ∈ (fun b => mul b e) '' L from (hLx e he).symm ▸ hr)
    rw [← hce, mul_assoc', heid]
  obtain ⟨q, hq, he⟩ := (show u ∈ (fun b => mul b p) '' L from hLp.symm ▸ hu.1)
  change mul q p = u at he
  refine ⟨q, hq, by rw [he, hu.2], fun r hr => ?_⟩
  rw [mul_assoc']
  refine habs _ (hLm p (hLE hp) q hq) ?_ r hr
  rw [← mul_assoc', mul_assoc' p q p, he, habs u hu.1 huid p hp]

/-- Move a point over a constant lower layer into the orbit closure of
the double constant, keeping it inside an arbitrary closed invariant set.
The projection of the layer action on the upper layer is assumed minimal
on its orbit closure. -/
theorem glue (G : Set (Maps Z)) (hne : G.Nonempty)
    (hc : ∀ p ∈ G, Continuous p.1 ∧ Continuous p.2)
    (hm : ∀ p ∈ G, ∀ q ∈ G, mul p q ∈ G)
    (D : ℤ → Z → Z) (hd : ∀ n, (id, D n) ∈ G)
    (x : Z) (B : Set Z)
    (hproj : ∀ A : Set Z, A.Nonempty → IsClosed A → A ⊆ B →
      (∀ p ∈ G, MapsTo p.2 A A) → B ⊆ A)
    (hbx : ∀ p ∈ G, p.2 x ∈ B) (hbc : IsClosed B)
    (P K : Set (Z × Z)) (hp : IsClosed P) (hk : IsClosed K)
    (hp' : ∀ p ∈ G, ∀ a b, (a,b) ∈ P → (p.1 a,p.2 b) ∈ P)
    (hk' : ∀ p ∈ G, ∀ a b, (a,b) ∈ K → (p.1 a,p.2 b) ∈ K)
    (hx : (x,x) ∈ P) (w : Z) (hw : (x,w) ∈ K)
    (hw' : (x,w) ∈ closure {z : Z × Z | z.1 ∈ B ∧ ∃ n, z.2 = D n z.1}) :
    (P ∩ K).Nonempty := by
  obtain ⟨L, hLn, hLc, hLE, hLm, hLi⟩ := ideal G hne hc hm
  have hpL (p) (h : p ∈ L) (a b : Z) (hab : (a,b) ∈ P) : (p.1 a, p.2 b) ∈ P :=
    closure_minimal (t := (fun q : Maps Z => (q.1 a,q.2 b)) ⁻¹' P)
      (fun q hq => hp' q hq _ _ hab)
      (hp.preimage (((continuous_apply a).comp continuous_fst).prodMk
        ((continuous_apply b).comp continuous_snd))) (hLE h)
  let pr := fun p : Maps Z => p.2 x
  have hpr : Continuous pr := (continuous_apply x).comp continuous_snd
  have hcover : B ⊆ pr '' L := by
    refine hproj _ (hLn.image _) (hLc.isCompact.image hpr).isClosed ?_ ?_
    · rintro _ ⟨p, h, rfl⟩
      exact closure_minimal (t := pr ⁻¹' B) (fun g hg => hbx g hg)
        (hbc.preimage hpr) (hLE h)
    · rintro p hp _ ⟨q, hq, rfl⟩
      exact ⟨_, hLm p (subset_closure hp) q hq, rfl⟩
  let A : Set (Maps Z × Z) := {z | z.1 ∈ L ∧ ∃ n, z.2 = D n (pr z.1)}
  let probe : Maps Z × Z → Z × Z := fun z => (pr z.1, z.2)
  have hprobe : Continuous probe := (hpr.comp continuous_fst).prodMk continuous_snd
  have hmem : (x,w) ∈ probe '' closure A := by
    refine closure_minimal ?_ (isClosed_closure.isCompact.image hprobe).isClosed hw'
    rintro ⟨z,v⟩ ⟨hz, n, hv⟩
    obtain ⟨q, hq, he⟩ := hcover hz
    change pr q = z at he
    subst z
    exact ⟨(q,v), subset_closure ⟨hq,n,hv⟩, rfl⟩
  obtain ⟨⟨p,b⟩, hab, he⟩ := hmem
  obtain ⟨hx', hb⟩ := Prod.mk.inj he
  change b = w at hb
  subst b
  change p.2 x = x at hx'
  have hpl : p ∈ L := closure_minimal (s := A) (t := Prod.fst ⁻¹' L)
    (fun _ hz => hz.1) (hLc.preimage continuous_fst) hab
  obtain ⟨q, hq, hqp, hright⟩ := hLi _ hpl
  have hqx : q.2 x = x := by
    have heq := congrFun (congrArg Prod.snd hqp) x
    change q.2 (p.2 (p.2 x)) = p.2 x at heq
    simpa only [hx'] using heq
  have hmid : (p.1 (q.1 x),w) ∈ P := by
    let f : Maps Z × Z → Z × Z := fun z => (z.1.1 (q.1 x),z.2)
    have hf : Continuous f :=
      ((continuous_apply _).comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd
    refine closure_minimal (t := f ⁻¹' P) ?_ (hp.preimage hf) hab
    rintro ⟨r,v⟩ ⟨hr,n,hv⟩
    have ha := hpL q hq x x hx
    rw [hqx] at ha
    have hb := hpL r hr _ _ ha
    change v = D n (r.2 x) at hv
    subst v
    exact hp' _ (hd n) _ _ hb
  refine ⟨(p.1 x, p.2 w), ?_, ?_⟩
  · have hh := hpL p hpl _ _ hmid
    have heq : p.1 (p.1 (q.1 x)) = p.1 x := congrFun (congrArg Prod.fst (hright p hpl)) x
    rwa [heq] at hh
  · exact closure_minimal (t := (fun q : Maps Z => (q.1 x,q.2 w)) ⁻¹' K)
      (fun q hq => hk' q hq _ _ hw)
      (hk.preimage (((continuous_apply x).comp continuous_fst).prodMk
        ((continuous_apply w).comp continuous_snd))) (hLE hpl)

end NilBohr.Face
