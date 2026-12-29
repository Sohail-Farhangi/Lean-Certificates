module
public import Covers.Panels

/-! Forcing all directed tail relations at once. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven
open Function MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal

variable {D : ℕ → Archive} {L : ℕ → ℕ} {η : ℕ → ℝ≥0∞} {R : Set ℕ}
    {X : Type} [TopologicalSpace X] {T : System X}

/-- Every earlier zero can choose its own restricted family of later ones. -/
structure Directed (D : ℕ → Archive) (R : Set ℕ) : Prop where
  same : ∀ u, (D u).question = (D 0).question
  repeatQ : (D 0).Repeats
  pos : 0 ∉ R
  follow : ∀ a ∈ (D 0).records, a.bit = false → ∃ u N, ∀ b ∈ (D u).records,
    N ≤ b.first → (D 0).question a.first = (D u).question b.first → b.bit = true →
      (a.d-b.d).natAbs ∈ R

theorem Directed.cross [CompactSpace X] [T2Space X] (d : Directed D R)
    (hm : T.Minimal) (hbad : ¬ T.Recurrent R) (k : ℕ) :
    Disjoint ((D 0).relation T k false) (⋂ u, (D u).relation T k true) := by
  apply disjoint_iff_forall_ne.mpr
  rintro p hp _ hq rfl
  apply hbad
  intro U ho hu
  obtain ⟨V,hv,⟨x,hx⟩,hproj⟩ := System.projection_open
    (M := (D 0).relation T k false ∩ ⋂ u, (D u).relation T k true) hm ⟨p,hp,hq⟩
    (((D 0).relation_closed T k false).inter (isClosed_iInter fun u =>
      (D u).relation_closed T k true))
    (fun j _ h => ⟨(D 0).relation_invariant T k false j h.1,mem_iInter.mpr fun u =>
      (D u).relation_invariant T k true j (mem_iInter.mp h.2 u)⟩)
    ho hu
  obtain ⟨y,hy,hm0,_⟩ := hproj x hx
  obtain ⟨a,ha,ka,ba,_,x',hx',hu'⟩ := (D 0).approximate T hm0 hv ho hx hy 0
  obtain ⟨u,N,hs⟩ := d.follow a ha ba
  obtain ⟨w,hw,_,hm1⟩ := hproj x' hx'
  obtain ⟨b,hb,kb,bb,hl,z,⟨_,hz⟩,ht⟩ := (D u).approximate T (mem_iInter.mp hm1 u)
    (hv.inter (ho.preimage (T.cont a.d))) ho ⟨hx',hu'⟩ hw N
  exact System.return_abs (a := a.d) (b := b.d) (x := z)
    (hs b hb hl (ka.trans kb.symm) bb) d.pos hz ht

variable [MeasurableSpace X] [BorelSpace X] [MetrizableSpace X] [CompactSpace X]

def Good (D : ℕ → Archive) (T : System X) (L : ℕ → ℕ) (p : Profile)
    (μ : ProbabilityMeasure X) := ∀ u, Carries (D u) T L p μ

theorem Available.force [Nonempty X] {p : Profile} (h : Available D L η p)
    (hη : ∑' i, η i ≠ ∞) (T : System X) :
    ∃ μ, T.ErgodicLaw μ ∧ Good D T L p μ := by
  obtain ⟨b⟩ := rectangles X
  let E (j : ℕ) := bad (D (Nat.unpair j).1) T p L b (Nat.unpair j).2
  obtain ⟨μ,he,ht⟩ := h.test hη (T := T) (E := E)
    (fun j => bad_open _ T p L b _) (fun j => bad_avoids _ T p L b _)
  refine ⟨μ,he,fun u => supports _ T p L b fun j => ?_⟩
  simpa only [E,Nat.unpair_pair] using ht (Nat.pair u j)

end Katznelson.Eleven
end
