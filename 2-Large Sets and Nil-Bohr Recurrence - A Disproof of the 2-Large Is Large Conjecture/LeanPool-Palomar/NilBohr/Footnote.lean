module

public import NilBohr.DensityCounterexample
public import NilBohr.BohrConsequences
public import NilBohr.PaperDefinitions
public import NilBohr.BoxColoring
public import NilBohr.FurtherQuestions

/-!
# Auxiliary claims in the introduction and Section 6

We collect the density counterexample in a single statement, prove the
hypergraph observation for arbitrary sets of vertices, and record the
finite-color arguments for Bohr neighborhoods and partitions.
-/

@[expose] public section

namespace NilBohr.Footnote

open DensityCounterexample GeneralDensity BoxColoring PaperDefinitions

/-- Footnote 2. For every partition into residue classes modulo at least
three, every color complement violates the desired lower bound. -/
theorem footnote_2 :
    (∀ A, density A ∈ Set.Icc (0 : ℝ) 1) ∧
    density ∅ = 0 ∧ density Set.univ = 1 ∧
    Monotone density ∧
    (∀ A t, density ((fun n => n + t) '' A) = density A) ∧
    (∀ (r : ℕ) (A : Fin r → Set ℕ), density (⋃ i, A i) ≤ ∑ i, density (A i)) ∧
    (∀ (r : ℕ) (hr : 3 ≤ r) (e : Fin r),
      density {n | residueColoring r (by omega) n ≠ e} = 1 / 2 ∧
      density {n | residueColoring r (by omega) n ≠ e} < 1 - 1 / (r : ℝ)) ∧
    ¬ ComplementDensityProperty density := by
  refine ⟨fun A => ⟨density_nonneg A,density_le_one A⟩,
    density_empty,density_univ,density_mono,density_translate,?_,
    residueColoring_complement_density,not_complementDensityProperty⟩
  intro r A
  simpa using density_finset_union_le Finset.univ A

/-- Remark 1.10. Each fiber meets every edge, its complement contains
no edge, and merging the colors into two nonempty classes gives both
merged colors on every edge. -/
theorem polychromatic {X : Type*} {r : ℕ} (edges : Set (Set X)) (c : X → Fin r)
    (hit : ∀ E ∈ edges, ∀ i, ∃ x ∈ E, c x = i) :
    (∀ i, ∀ E ∈ edges, (E ∩ {x | c x = i}).Nonempty ∧ ¬ E ⊆ {x | c x ≠ i}) ∧
    (∀ b : Fin r → Fin 2, Function.Surjective b →
      ∀ E ∈ edges, ∃ x ∈ E, ∃ y ∈ E, b (c x) ≠ b (c y)) := by
  constructor
  · intro i E hE
    obtain ⟨x,hx,he⟩ := hit E hE i
    exact ⟨⟨x,hx,he⟩, fun h => h hx he⟩
  · intro b hb E hE
    obtain ⟨i,hi⟩ := hb 0
    obtain ⟨j,hj⟩ := hb 1
    obtain ⟨x,hx,hxc⟩ := hit E hE i
    obtain ⟨y,hy,hyc⟩ := hit E hE j
    exact ⟨x,hx,y,hy,by rw [hxc,hyc,hi,hj]; decide⟩

/-- The finite deletion principle in Remark 1.10. -/
theorem delete_smallest {X : Type*} {r : ℕ} (hr : 0 < r) (A : Finset X)
    (edges : Set (Set X)) (c : X → Fin r)
    (hit : ∀ E ∈ edges, ∀ i, ∃ x ∈ E, c x = i) :
    ∃ e : Fin r, (∀ i, (A.filter fun x => c x = e).card ≤ (A.filter fun x => c x = i).card) ∧
      (∀ E ∈ edges, ¬ E ⊆ (↑(A.filter fun x => c x ≠ e) : Set X)) ∧
      (1 - 1 / (r : ℝ)) * A.card ≤ ((A.filter fun x => c x ≠ e).card : ℝ) := by
  classical
  have hpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0,hr⟩,Finset.mem_univ _⟩
  obtain ⟨e,_,hmin⟩ := Finset.exists_min_image Finset.univ
    (fun i => (A.filter fun x => c x = i).card) hne
  refine ⟨e,fun i => hmin i (Finset.mem_univ _),?_,?_⟩
  · intro E hE hs
    obtain ⟨x,hx,hxc⟩ := hit E hE e
    exact (Finset.mem_filter.mp (hs hx)).2 hxc
  · have havg : (A.card : ℝ) ≤
        (Finset.univ : Finset (Fin r)).card • ((A.card : ℝ) / r) := by
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by field_simp)
    obtain ⟨i,hi,hle⟩ := Finset.exists_card_fiber_le_of_card_le_nsmul
      (s := A) (t := Finset.univ) (f := c) (b := (A.card : ℝ) / r) hne havg
    have hm : ((A.filter fun x => c x = e).card : ℝ) ≤ (A.card : ℝ) / r :=
      le_trans (by exact_mod_cast hmin i hi) hle
    have hsum : ((A.filter fun x => c x = e).card : ℝ) +
        (A.filter fun x => c x ≠ e).card = (A.card : ℝ) := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := A) (fun x => c x = e)
    rw [sub_mul,one_mul,one_div,← div_eq_inv_mul]
    linarith

/-- The claim after Definition 1.3. A set disjoint from a Bohr
neighborhood can be avoided already by monochromatic pairs. -/
theorem no_pairs {S : Set ℕ} (hS : ¬ BohrRecurrent S) :
    ∃ r : ℕ, 0 < r ∧ ∃ c : ℕ → Fin r,
      ∀ a d : ℕ, 0 < d → d ∈ S → c (a + d) ≠ c a := by
  classical
  unfold BohrRecurrent at hS
  push Not at hS
  obtain ⟨m,_,α,ε,hε,hbad⟩ := hS
  let t := ε / 10
  have ht : 0 < t := by unfold t; positivity
  let f (n : ℕ) (i : Fin m) := α i * n - (round (α i * n) : ℝ)
  have hf (n : ℕ) (i : Fin m) : f n i ∈ Set.Ico (-(1/2 : ℝ)) (1/2) :=
    centered_residual_mem _
  let A := Fin m → Fin (binCount t)
  let c (n : ℕ) : A := smallBoxColor t ht (f n) (hf n)
  let e := Fintype.equivFin A
  refine ⟨_, Fintype.card_pos_iff.mpr ⟨c 0⟩, e ∘ c, ?_⟩
  intro a d hd hmem he
  obtain ⟨i,hi⟩ := hbad d hd hmem
  have hy := same_color_mem_common_box t ht _ _ (hf a) (hf (a+d)) (e.injective he) i
  have hx := same_color_mem_common_box t ht _ _ (hf a) (hf a) rfl i
  have hdiff : |f (a+d) i - f a i| < ε := by
    have htε : t < ε := by dsimp [t]; linarith
    exact abs_lt.mpr ⟨by linarith [hx.2,hy.1],by linarith [hx.1,hy.2]⟩
  let z := round (α i * (↑(a+d) : ℝ)) - round (α i * (a : ℝ))
  have hsub : α i * d - (z : ℝ) = f (a+d) i - f a i := by
    dsimp [z,f]
    push_cast
    ring
  exact (not_lt.mpr hi) ((integerDistance_le_distance_to_integer _ z).trans_lt
    (by rw [hsub]; exact hdiff))

/-- The ordinary van der Waerden theorem, in Definition 1.1. -/
theorem large_univ : VanDerWaerdenLarge Set.univ := by
  intro r _ k hk c
  obtain ⟨_,_,h⟩ := finite_vanDerWaerden_positive_start r k (by omega)
  obtain ⟨a,d,ha,hd,_,hm⟩ := h c
  exact ⟨a,d,ha,hd,Set.mem_univ _,hm⟩

/-- The converse implication to the property asked about in Question
6.3. Every finite cover of a large set has a large member. -/
theorem large_partition_regular {S : Set ℕ} (hS : VanDerWaerdenLarge S)
    {ι : Type} [Fintype ι] (A : ι → Set ℕ) (hcover : S ⊆ ⋃ i, A i) :
    ∃ i, VanDerWaerdenLarge (A i) := by
  classical
  by_contra h
  unfold VanDerWaerdenLarge at h
  push Not at h
  choose r hr k hk c hc using h
  let C := ∀ i, Fin (r i)
  let e := Fintype.equivFin C
  let f (n : ℕ) : C := fun i => c i n
  let K := 2 + ∑ i, k i
  obtain ⟨a,d,ha,hd,hs,hm⟩ := hS (Fintype.card C)
    (Fintype.card_pos_iff.mpr ⟨f 0⟩) K (by dsimp [K]; omega) (e ∘ f)
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hcover hs)
  obtain ⟨j,hj,he⟩ := hc i a d ha hd hi
  have hle : k i ≤ ∑ l, k l :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact he (congrFun (e.injective (hm j (by dsimp [K]; omega))) i)

/-- In particular, in every such partition some cell is 2-large. -/
theorem two_large_cell {S : Set ℕ} (hS : VanDerWaerdenLarge S)
    {ι : Type} [Fintype ι] (A : ι → Set ℕ) (hcover : S ⊆ ⋃ i, A i) :
    ∃ i, TwoLarge (A i) := by
  obtain ⟨i,h⟩ := large_partition_regular hS A hcover
  exact ⟨i,h 2 (by decide)⟩

end NilBohr.Footnote
