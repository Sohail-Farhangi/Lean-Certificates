module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Data.List.Sublists
public import Mathlib.Combinatorics.Hindman
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Ordered finite products

The finite unions lemma is proved using the infinite partition theorem for
finite products in the free monoid. Working with words retains the order of
the indices, including when different positions carry equal group elements.
-/

@[expose] public section

open Filter
namespace Szemeredi

variable {G : Type*} [Monoid G]

/-- Products of nonempty sublists, in increasing index order. -/
def FP (l : List G) : Set G := {x | ∃ t : List G, t.Sublist l ∧ t ≠ [] ∧ t.prod = x}

/-- Every list of length r has a nonempty product in D. -/
def IPstar (r : ℕ) (D : Set G) : Prop :=
  ∀ l : List G, l.length = r → ∃ x ∈ FP l, x ∈ D

/-- Ordered blocks, with gaps permitted both between and inside blocks. -/
def Blocks (l h : List G) : Prop :=
  ∃ T : List (List G), T.flatten.Sublist l ∧ (∀ t ∈ T, t ≠ []) ∧ T.map List.prod = h

/-- Finite products including the empty product, with duplicates removed. -/
noncomputable def fullFP (l : List G) : Finset G := by
  classical
  exact (l.sublists.map List.prod).toFinset

theorem mem_fullFP_iff {l : List G} {x : G} :
    x ∈ fullFP l ↔ ∃ t : List G, t.Sublist l ∧ t.prod = x := by
  classical
  simp only [fullFP, List.mem_toFinset, List.mem_map, List.mem_sublists]

@[simp] theorem mem_fullFP {l : List G} {x : G} : x ∈ fullFP l ↔ x = 1 ∨ x ∈ FP l := by
  rw [mem_fullFP_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    by_cases h : t = []
    · exact Or.inl (by simp [h])
    · exact Or.inr ⟨t, ht, h, rfl⟩
  · rintro (rfl | ⟨t,ht,_,rfl⟩)
    · exact ⟨[], List.nil_sublist _, rfl⟩
    · exact ⟨t, ht, rfl⟩

theorem card_fullFP (l : List G) : (fullFP l).card ≤ 2 ^ l.length := by
  classical
  simpa only [fullFP, List.length_map, List.length_sublists] using
    (l.sublists.map List.prod).toFinset_card_le

theorem IPstar.mono {r : ℕ} {A B : Set G} (ha : IPstar r A) (h : A ⊆ B) : IPstar r B := by
  intro l hl
  obtain ⟨x, hx, hxA⟩ := ha l hl
  exact ⟨x, hx, h hxA⟩

theorem FP_sublist {l l' : List G} (h : l.Sublist l') : FP l ⊆ FP l' := by
  rintro _ ⟨t,ht,ht',rfl⟩
  exact ⟨t, ht.trans h, ht', rfl⟩

theorem IPstar.increase {r s : ℕ} {A : Set G} (ha : IPstar r A) (hrs : r ≤ s) :
    IPstar s A := by
  intro l hl
  obtain ⟨x,hx,hxA⟩ := ha (l.take r) (by rw [List.length_take, hl, min_eq_left hrs])
  exact ⟨x, FP_sublist (List.take_sublist _ _) hx, hxA⟩

theorem Blocks.sublist {l h h' : List G} (hb : Blocks l h) (hs : h'.Sublist h) : Blocks l h' := by
  obtain ⟨T, hT, hne, rfl⟩ := hb
  obtain ⟨V,hV,rfl⟩ := List.sublist_map_iff.mp hs
  exact ⟨V, hV.flatten.trans hT, fun t ht => hne t (hV.subset ht), rfl⟩

theorem Blocks.subset {l h : List G} (hb : Blocks l h) : FP h ⊆ FP l := by
  obtain ⟨T, hT, hne, rfl⟩ := hb
  rintro _ ⟨t,ht,h',rfl⟩
  obtain ⟨V,hV,rfl⟩ := List.sublist_map_iff.mp ht
  refine ⟨V.flatten, hV.flatten.trans hT, ?_, List.prod_flatten⟩
  cases V with
  | nil => exact (h' rfl).elim
  | cons t V =>
    exact List.flatten_ne_nil_iff.mpr ⟨t, List.mem_cons_self,
      hne t (hV.subset List.mem_cons_self)⟩

private theorem snoc_cases {l : List G} {x g : G} (hx : x ∈ FP (l ++ [g])) :
    x ∈ FP l ∨ ∃ a ∈ fullFP l, a * g = x := by
  obtain ⟨t, ht, hne, rfl⟩ := hx
  have hs : t.reverse.Sublist (g :: l.reverse) := by simpa using ht.reverse
  rcases List.sublist_cons_iff.mp hs with h | ⟨r,hr,hs'⟩
  · exact Or.inl ⟨t, by simpa using h.reverse, hne, rfl⟩
  · have eq : t = r.reverse ++ [g] := by simpa using congrArg List.reverse hr
    refine Or.inr ⟨r.reverse.prod, mem_fullFP_iff.mpr ⟨r.reverse, by simpa using hs'.reverse, rfl⟩, ?_⟩
    simp [eq]

/-- Products from a maximal list avoiding D supply a cover.
No cancellation or inversion is needed. -/
theorem IPstar.cover {q : ℕ} {D : Set G} (h : IPstar q D) (hq : 0 < q) :
    ∃ L : Finset G, L.card ≤ 2 ^ (q - 1) ∧ ∀ g, ∃ a ∈ L, a * g ∈ D := by
  classical
  by_contra hbad
  have avoid (n : ℕ) (hn : n ≤ q) : ∃ l : List G, l.length = n ∧ ∀ x ∈ FP l, x ∉ D := by
    induction n with
    | zero =>
      refine ⟨[], rfl, ?_⟩
      rintro _ ⟨t,ht,hne,rfl⟩
      exact (hne (List.sublist_nil.mp ht)).elim
    | succ n ih =>
      obtain ⟨l,hl,ha⟩ := ih (by omega)
      have hc : (fullFP l).card ≤ 2 ^ (q - 1) :=
        (card_fullFP l).trans (Nat.pow_le_pow_right (by decide) (by omega))
      have hex : ∃ g : G, ∀ a ∈ fullFP l, a * g ∉ D := by
        by_contra! hh
        exact hbad ⟨fullFP l, hc, hh⟩
      obtain ⟨g,hg⟩ := hex
      refine ⟨l ++ [g], by simp [hl], ?_⟩
      intro x hx
      rcases snoc_cases hx with h | ⟨a,ha,rfl⟩
      · exact ha x h
      · exact hg a ha
  obtain ⟨l, hl, ha⟩ := avoid q le_rfl
  obtain ⟨x,hx,hxD⟩ := h l hl
  exact ha x hx hxD

/-- Initial segment of a stream. -/
def firstTerms (a : Stream' G) (n : ℕ) : List G := (List.range n).map a.get

omit [Monoid G] in
@[simp] theorem firstTerms_length (a : Stream' G) (n : ℕ) :
    (firstTerms a n).length = n := by simp [firstTerms]

omit [Monoid G] in
theorem firstTerms_succ (a : Stream' G) (n : ℕ) :
    firstTerms a (n+1) = a.head :: firstTerms a.tail n := by
  simp only [firstTerms, List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

/-- Change between the stream formulation of Mathlib and the list formulation. -/
theorem hindman_iff {a : Stream' G} {x : G} :
    Hindman.FP a x ↔ ∃ n, x ∈ FP (firstTerms a n) := by
  constructor
  · intro hx
    induction hx with
    | head b =>
      exact ⟨1, [b.head], by rw [firstTerms_succ]; simp, by simp, by simp⟩
    | of_tail b m _ ih =>
      obtain ⟨n,t,ht,hn,hp⟩ := ih
      exact ⟨n+1, t, by rw [firstTerms_succ]; exact ht.cons _, hn, hp⟩
    | cons b m _ ih =>
      obtain ⟨n,t,ht,_,rfl⟩ := ih
      exact ⟨n+1, b.head :: t, by rw [firstTerms_succ]; exact List.cons_sublist_cons.mpr ht, by simp,
        by simp⟩
  · rintro ⟨n,hn⟩
    induction n generalizing a x with
    | zero =>
      obtain ⟨t,ht,hne,rfl⟩ := hn
      exact (hne (List.sublist_nil.mp ht)).elim
    | succ n ih =>
      rw [firstTerms_succ] at hn
      obtain ⟨t,ht,hne,rfl⟩ := hn
      rcases List.sublist_cons_iff.mp ht with h | ⟨r,rfl,hr⟩
      · exact .of_tail _ _ (ih ⟨t,h,hne,rfl⟩)
      · by_cases he : r = []
        · simp only [he, List.prod_cons, List.prod_nil, mul_one]
          exact .head _
        · rw [List.prod_cons]
          exact .cons _ _ (ih ⟨r,hr,he,rfl⟩)

private def letters : Stream' (FreeMonoid ℕ) := fun i => FreeMonoid.of i

private theorem word_of_letters {w : FreeMonoid ℕ} (hw : Hindman.FP letters w) :
    w.toList ≠ [] ∧ ∃ n, w.toList.Sublist (List.range n) := by
  obtain ⟨n,t,ht,hne,rfl⟩ := hindman_iff.mp hw
  change t.Sublist ((List.range n).map FreeMonoid.of) at ht
  obtain ⟨v,hv,rfl⟩ := List.sublist_map_iff.mp ht
  have he : FreeMonoid.toList (v.map FreeMonoid.of).prod = v := by
    clear hv hne hw ht
    induction v with
    | nil => simp
    | cons a v ih =>
      rw [List.map_cons, List.prod_cons, FreeMonoid.toList_mul, ih]
      simp
  rw [he]
  exact ⟨fun h => hne (by rw [h, List.map_nil]), n, hv⟩

/-- Index blocks represented in increasing order. Each nonempty union is
represented by concatenation of a nonempty sublist of the blocks. -/
def OrderedUnions (n k : ℕ) (T : List (List ℕ)) : Prop :=
  T.length = k ∧ T.flatten.Sublist (List.range n) ∧ ∀ t ∈ T, t ≠ []

private theorem infinite_unions {m : ℕ} (c : List ℕ → Fin m) (k : ℕ) (hk : 0 < k) :
    ∃ n T, OrderedUnions n k T ∧ ∃ i, ∀ V : List (List ℕ),
      V.Sublist T → V ≠ [] → c V.flatten = i := by
  let cells (i : Fin m) : Set (FreeMonoid ℕ) :=
    {w | Hindman.FP letters w ∧ c w.toList = i}
  have cover : ∀ w, Hindman.FP letters w → w ∈ ⋃₀ Set.range cells :=
    fun w hw => Set.mem_sUnion.mpr ⟨_, ⟨c w.toList,rfl⟩, hw, rfl⟩
  obtain ⟨_, ⟨i,rfl⟩, b, hb⟩ :=
    Hindman.FP_partition_regular letters _ (Set.finite_range cells) cover
  let R := firstTerms b k
  have Rne : R ≠ [] := fun h => by
    have h' : R.length = k := firstTerms_length b k
    rw [h, List.length_nil] at h'
    omega
  have sub (V : List (FreeMonoid ℕ)) (hV : V.Sublist R) (hne : V ≠ []) :
      Hindman.FP letters V.prod ∧ c V.prod.toList = i :=
    hb V.prod (hindman_iff.mpr ⟨k,V,hV,hne,rfl⟩)
  obtain ⟨_,n,hs⟩ := word_of_letters (sub R (.refl _) Rne).1
  rw [FreeMonoid.toList_prod] at hs
  refine ⟨n, R.map FreeMonoid.toList, ⟨by simp [R],hs,?_⟩, i, ?_⟩
  · intro t ht
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ht
    have hm := sub [w] (List.singleton_sublist.mpr hw) (by simp)
    simpa using (word_of_letters hm.1).1
  · intro V hV hne
    obtain ⟨W,hW,rfl⟩ := List.sublist_map_iff.mp hV
    rw [← FreeMonoid.toList_prod]
    exact (sub W hW (fun h => hne (by simp [h]))).2

/-- Uniform bound for finite unions. The colouring is allowed to be total
on lists, but the conclusion only tests increasing nonempty subsets of
the indicated initial segment. -/
def UniformUnions (n m k : ℕ) : Prop :=
  ∀ c : List ℕ → Fin m, ∃ T, OrderedUnions n k T ∧
    ∃ i, ∀ V : List (List ℕ), V.Sublist T → V ≠ [] → c V.flatten = i

theorem uniform_unions_exists (m k : ℕ) :
    ∃ n, 0 < n ∧ k ≤ n ∧ UniformUnions n m k := by
  classical
  by_cases hk : k = 0
  · subst k
    refine ⟨1,by decide,le_of_lt (by decide),fun c => ⟨[],?_,c [],?_⟩⟩
    · exact ⟨rfl,List.nil_sublist _,by simp⟩
    · exact fun V hV hne => (hne (List.sublist_nil.mp hV)).elim
  by_contra hn
  have bad (n : ℕ) : ∃ c : List ℕ → Fin m, ¬ (∃ T, OrderedUnions (k+n) k T ∧
      ∃ i, ∀ V : List (List ℕ), V.Sublist T → V ≠ [] → c V.flatten = i) := by
    apply Classical.byContradiction
    intro hc
    apply hn
    exact ⟨k+n,by omega,by omega,fun c => Classical.byContradiction fun h => hc ⟨c,h⟩⟩
  choose c hc using bad
  let p := Ultrafilter.of (atTop : Filter ℕ)
  have pointwise (w : List ℕ) : ∃ i, ∀ᶠ n in p, c n w = i :=
    (Ultrafilter.eventually_exists_iff (f := p) (P := fun i n => c n w = i)).mp
      (Eventually.of_forall fun n => ⟨c n w,rfl⟩)
  choose d hd using pointwise
  obtain ⟨N,T,⟨hT,hsub,hne⟩,i,hi⟩ := infinite_unions d k (by omega)
  have big : ∀ᶠ n in p, N ≤ n :=
    (eventually_ge_atTop N).filter_mono (Ultrafilter.of_le _)
  have agree : ∀ᶠ n in p, ∀ V ∈ (↑T.sublists.toFinset : Set (List (List ℕ))),
      c n V.flatten = d V.flatten :=
    (eventually_all_finite T.sublists.toFinset.finite_toSet).mpr (fun V _ => hd V.flatten)
  obtain ⟨n,hn',ha⟩ := (big.and agree).exists
  refine hc n ⟨T, ⟨hT,hsub.trans (List.range_sublist.mpr (by omega)),hne⟩, i, ?_⟩
  intro V hV hv
  exact (ha V (List.mem_toFinset.mpr (List.mem_sublists.mpr hV))).trans (hi V hV hv)

/-- A choice of uniform finite unions numbers, always positive. -/
noncomputable def U (m k : ℕ) : ℕ := Classical.choose (uniform_unions_exists m k)

theorem U_pos (m k : ℕ) : 0 < U m k := (Classical.choose_spec (uniform_unions_exists m k)).1

theorem le_U (m k : ℕ) : k ≤ U m k := (Classical.choose_spec (uniform_unions_exists m k)).2.1

/-- Finite unions lemma. -/
theorem finite_unions (m k : ℕ) : UniformUnions (U m k) m k :=
  (Classical.choose_spec (uniform_unions_exists m k)).2.2

private theorem map_positions (l : List G) :
    (List.range l.length).map (fun i => l[i]?.getD 1) = l := by
  apply List.ext_getElem (by simp)
  intro i _ h
  simp [List.getElem?_eq_getElem h]

/-- For a colouring of the products, extract ordered blocks whose products
are monochromatic. The list length depends only on the number of colours
and the number of desired blocks. -/
theorem monochromatic_blocks {m k : ℕ} (c : G → Fin m) (l : List G)
    (hl : l.length = U m k) :
    ∃ h : List G, Blocks l h ∧ h.length = k ∧ ∃ i, ∀ x ∈ FP h, c x = i := by
  let f (i : ℕ) := l[i]?.getD 1
  obtain ⟨T,⟨hT,hsub,hne⟩,i,hi⟩ := finite_unions m k (fun t => c (t.map f).prod)
  let V := T.map (List.map f)
  refine ⟨V.map List.prod,⟨V,?_,?_,rfl⟩,by simp [V,hT],i,?_⟩
  · have hs := hsub.map f
    rw [List.map_flatten, ← hl, map_positions l] at hs
    exact hs
  · intro t ht
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ht
    exact fun hh => hne w hw (List.map_eq_nil_iff.mp hh)
  · rintro _ ⟨t,ht,ht',rfl⟩
    obtain ⟨W,hW,rfl⟩ := List.sublist_map_iff.mp ht
    obtain ⟨Z,hZ,rfl⟩ := List.sublist_map_iff.mp hW
    have hz : Z ≠ [] := fun he => ht' (by simp [he])
    simpa only [List.map_flatten, List.prod_flatten] using hi Z hZ hz

/-- A list of length U(2,max(r,s)) has s ordered blocks with all
nonempty products inside the given IP-star set. -/
theorem IPstar.block {r s : ℕ} {A : Set G} (ha : IPstar r A) (l : List G)
    (hl : l.length = U 2 (max r s)) :
    ∃ h : List G, Blocks l h ∧ h.length = s ∧ FP h ⊆ A := by
  classical
  let c (x : G) : Fin 2 := if x ∈ A then 0 else 1
  obtain ⟨h,hb,hh,i,hi⟩ := monochromatic_blocks c l hl
  obtain ⟨x,hx,hxA⟩ := ha.increase (le_max_left r s) h hh
  have hi0 : i = 0 := by rw [← hi x hx]; simp [c,hxA]
  refine ⟨h.take s,hb.sublist (List.take_sublist _ _),?_,?_⟩
  · rw [List.length_take, hh, min_eq_left (le_max_right _ _)]
  · intro y hy
    have he := (hi y (FP_sublist (List.take_sublist _ _) hy)).trans hi0
    by_contra hy'
    simp [c,hy'] at he

/-- Uniform rank for intersections. The index set may be empty. -/
theorem IPstar.inter {u m : ℕ} {ι : Type*} (F : Finset ι) (hm : F.card ≤ m)
    (A : ι → Set G) (ha : ∀ i ∈ F, IPstar u (A i)) :
    IPstar (U m u) {x | ∀ i ∈ F, x ∈ A i} := by
  classical
  intro l hl
  have hx : (FP l).Nonempty := by
    have hne : l ≠ [] := by
      have hn := U_pos m u
      intro h
      rw [h, List.length_nil] at hl
      omega
    exact ⟨l.prod,l,.refl _,hne,rfl⟩
  by_contra hbad
  have missing (x : G) (h : x ∈ FP l) : ∃ i : ↥F, x ∉ A i := by
    by_contra! h'
    exact hbad ⟨x,h,fun i hi => h' ⟨i,hi⟩⟩
  choose f hf using missing
  let e : ↥F → Fin m := fun i => Fin.castLE hm (F.equivFin i)
  have he : Function.Injective e :=
    (Fin.castLE_injective hm).comp F.equivFin.injective
  let c (x : G) := if h : x ∈ FP l then e (f x h) else e (f hx.choose hx.choose_spec)
  obtain ⟨t,hb,ht,j,hj⟩ := monochromatic_blocks c l hl
  have htne : t ≠ [] := by
    intro h
    rw [h, List.length_nil] at ht
    let i := f hx.choose hx.choose_spec
    obtain ⟨_, ⟨v,hv,hne,_⟩,_⟩ := ha i i.property [] ht
    exact hne (List.sublist_nil.mp hv)
  have htp : t.prod ∈ FP t := ⟨t,.refl _,htne,rfl⟩
  let i := f t.prod (hb.subset htp)
  obtain ⟨y,hy,hyA⟩ := ha i i.property t ht
  have eq : f y (hb.subset hy) = i := by
    apply he
    simpa only [c, dite_eq_left (hb.subset hy), dite_eq_left (hb.subset htp), i] using
      (hj y hy).trans (hj t.prod htp).symm
  exact hf y (hb.subset hy) (by rw [eq]; exact hyA)

end Szemeredi
