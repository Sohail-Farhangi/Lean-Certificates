module
public import Revision.ZMJStable

/-! The contravariant Koopman action of the affine reindexing group. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
open Polynomial Degree Clock Joining
variable {Z : Process} {J : Law Z}
namespace Stable
variable (h : Stable J)

def aff (u : Poly) (t : ℤ) : Sym (B J.plane.μ) :=
  AlgEquiv.ofAlgHom (B.pull (h u t)) (B.pull (h (-taylor (-t) u) (-t)))
    (AlgHom.ext fun x => (B.pull_comp (h u t) (h _ _) x).trans (B.pull_id _
      (fun z => by rw [r_add,map_neg,taylor_taylor,add_neg_cancel,taylor_zero,
        add_neg_cancel]; exact r_zero Z z) x))
    (AlgHom.ext fun x => (B.pull_comp (h (-taylor (-t) u) (-t)) (h u t) x).trans (B.pull_id _
      (fun z => by rw [r_add,neg_add_cancel,neg_add_cancel]; exact r_zero Z z) x))

theorem aff_plane (v : Pair) : h.aff (C v.1) v.2 = onAlg J.plane v := by
  apply AlgEquiv.ext
  intro x
  apply B.ext
  apply (B.pull_ae (h _ _) x).trans
  rw [r_const]
  exact (along v x).symm

theorem aff_mul (u : Poly) (t : ℤ) (v : Poly) (s : ℤ) :
    h.aff u t * h.aff v s = h.aff (u + taylor t v) (t+s) := by
  apply AlgEquiv.ext
  intro x
  apply B.ext
  change (B.pull (h u t) (B.pull (h v s) x)).rep =ᵐ[J.seq.μ] _
  have hh := B.pull_comp (h u t) (h v s) x
  apply (EventuallyEq.of_eq (congrArg B.rep hh)).trans
  apply (B.pull_ae ((h _ _).comp (h _ _)) x).trans
  have eq := congrArg (x.rep ∘ ·) (r_add Z u v t s)
  exact (EventuallyEq.of_eq eq).trans (B.pull_ae (h _ _) x).symm
end Stable
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
