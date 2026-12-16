module
public import Katznelson.Minimal
public import Mathlib.Topology.Metrizable.Urysohn

/-! Three equivalent notions of topological recurrence (Proposition 2.1). -/
@[expose] public section
noncomputable section
namespace Katznelson
open Set
variable {R : Set ℕ} {q : ℕ}

theorem DiffRec.top (h : DiffRec R) : TopRec R := by
  intro X τ c m nx T hm U ho hu
  obtain ⟨x,hx⟩ := hu
  let A : Set ℤ := {i | T i x ∈ U}
  have hs : Syndetic A := by
    obtain ⟨F,hF⟩ := System.finite_cover hm ho ⟨x,hx⟩
    refine ⟨F,fun t => ?_⟩
    obtain ⟨j,hj,hw⟩ := hF (T t x)
    exact ⟨j,hj, show T (t+j) x ∈ U by rw [add_comm,T.add]; exact hw⟩
  by_contra hn
  apply h A hs
  intro n hr hp t ht ht'
  exact hn ⟨n,hr,hp,T t x,ht,by rw [← T.add,add_comm]; exact ht'⟩

theorem ChromaticRec.diff (h : ChromaticRec R) : DiffRec R := by
  intro A hs hi
  obtain ⟨F,hF⟩ := hs
  choose c hc using (show ∀ t : ℤ, ∃ j : F, t + j.val ∈ A from by
    intro t
    obtain ⟨j,hj,ha⟩ := hF t
    exact ⟨⟨j,hj⟩,ha⟩)
  let e := Fintype.equivFin F
  apply h (Fintype.card F)
  refine ⟨e ∘ c,fun n hn hp t he => hi n hn hp _ (hc t) ?_⟩
  have h' := hc (t+n)
  rw [e.injective he,add_right_comm] at h'
  exact h'

/-- The configuration space cannot lose properness upon passing to a limit. -/
theorem proper_closed (R : Set ℕ) (q : ℕ) :
    IsClosed {f : ℤ → Fin q | Proper R f} := by
  let C (n : ℕ) (i : ℤ) := {f : ℤ → Fin q | f (i+n) ≠ f i}
  have hc (n : ℕ) (i : ℤ) : IsClosed (C n i) :=
    by
      let f := fun c : ℤ → Fin q => (c (i+n), c i)
      have h : Continuous f := (continuous_apply _).prodMk (continuous_apply _)
      exact IsClosed.preimage h (isClosed_discrete {p : Fin q × Fin q | p.1 ≠ p.2})
  have he : {f : ℤ → Fin q | Proper R f} =
      ⋂ (n : ℕ) (_ : n ∈ R) (_ : 0 < n) (i : ℤ), C n i := by
    ext f
    simp only [Proper,C,mem_ofPred_eq,mem_iInter]
  rw [he]
  exact isClosed_iInter fun n => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter (hc n)

theorem proper_invariant (R : Set ℕ) (q : ℕ) :
    (System.shift (Fin q)).Invariant {f | Proper R f} := by
  intro j c hc n hn hp x
  change c (x+n+j) ≠ c (x+j)
  rw [add_right_comm]
  exact hc n hn hp (x+j)

/-- For the fixed-color statement we keep *all* q cylinders, including empty ones. -/
theorem Colorable.witness (h : Colorable R q) :
    ∃ Y : Set (ℤ → Fin q), Y.Nonempty ∧ IsClosed Y ∧
    ∃ hi : (System.shift (Fin q)).Invariant Y,
      let S := (System.shift (Fin q)).Restricted Y hi
      S.Minimal ∧ ∃ U : Fin q → Set Y, (∀ j, IsOpen (U j)) ∧
        (∀ y, ∃ j, y ∈ U j) ∧ ∀ j, ¬ S.Returns R (U j) := by
  obtain ⟨Y,hY,hn,hc,hi,hm⟩ := System.min_inside (A := {f : ℤ → Fin q | Proper R f}) h (proper_closed R q) (proper_invariant R q)
  refine ⟨Y,hn,hc,hi,hm,fun j => {y | y.val 0 = j},?_,fun y => ⟨y.val 0,rfl⟩,?_⟩
  · intro j
    have h0 : Continuous (fun y : Y => y.val 0) :=
      (continuous_apply (0 : ℤ)).comp continuous_subtype_val
    exact IsOpen.preimage h0 (isOpen_discrete {j})
  · rintro j ⟨n,hr,hp,y,hx,hy⟩
    change y.val 0 = j at hx
    change y.val (0+n) = j at hy
    exact hY y.property n hr hp 0 (hy.trans hx.symm)

theorem TopRec.chromatic (h : TopRec R) : ChromaticRec R := by
  intro q hc
  obtain ⟨Y,hn,hcl,hi,hm,U,ho,hc',hbad⟩ := hc.witness
  have : Nonempty Y := hn.to_subtype
  have : CompactSpace Y := isCompact_iff_compactSpace.mp hcl.isCompact
  obtain ⟨y⟩ := hn.to_subtype
  obtain ⟨j,hj⟩ := hc' y
  exact hbad j (h _ hm (U j) (ho j) ⟨y,hj⟩)

theorem dictionary (R : Set ℕ) :
    (TopRec R ↔ DiffRec R) ∧ (DiffRec R ↔ ChromaticRec R) :=
  ⟨⟨fun h => h.chromatic.diff, DiffRec.top⟩,⟨fun h => TopRec.chromatic (DiffRec.top h), ChromaticRec.diff⟩⟩

end Katznelson
end
