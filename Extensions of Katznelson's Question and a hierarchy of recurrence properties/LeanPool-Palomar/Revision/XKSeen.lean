module
public import Revision.XKLoops
public import Revision.XKImage

/-! The observed group of transformations is compact Hausdorff and inherits its length from the continuation tests. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression
open Hull Drive
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X} [Fact (Distal T)]

variable (A : Kin T)

def watching (x : X) : Seen A → A.Out :=
  Quotient.lift (fun p : E T => A.send (p.val x))
    (fun p q h => (seen_eq A p q).mp (Quotient.sound h) x)

theorem watches (x : X) : Continuous (watching A x) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (A.cont.comp (ellis_eval T x))

theorem separated (hm : T.Minimal) : T2Space (Seen A) := by
  have := A.haus hm
  let f := fun p : Seen A => fun x => watching A x p
  have hf : Continuous f := continuous_pi (watches A)
  have hi : Injective f := by
    intro p q
    obtain ⟨p,rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨q,rfl⟩ := QuotientGroup.mk_surjective q
    exact fun h => (seen_eq A p q).mpr (congrFun h)
  exact (hf.isClosedEmbedding hi).isEmbedding.t2Space

abbrev layer (hm : T.Minimal) (k : ℕ) := station hm (Set.Iic k)

def observed (hm : T.Minimal) (k : ℕ) : Tower (Seen (layer hm k)) := by
  have := separated (layer hm k) hm
  refine imageTower (QuotientGroup.mk' _) QuotientGroup.continuous_mk
    (QuotientGroup.mk'_surjective _) k ?_
  intro p hp
  rw [QuotientGroup.ker_mk',invisible_iff]
  intro x I _ u hi h
  have hh : p ∈ levels (E T) (Fintype.card I) :=
    antitone_nat_of_succ_le (reduceLevel (G:=E T)) (show Fintype.card I ≤ k from hi) hp
  exact kills u hm h hh x


end Katznelson.RightGroup
end
