module

public import PCoeff.ScoreSpot
public import PCoeff.ScoreDual

/-! # Explicit independent probes away from one slope -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
open Return Radial PMix.SectionMap PMix.Marker PMix.Fixed.Pencil
variable {k n m : ℕ} {r p : Rows (Fin k)} {A J l b q : List (Arrow (Fin k))}
  {x y z v f τ : Space k} {s t u a c d D R M δ : ℝ} {i j w o : Fin k}
  {U V : List (Fin k)} {H : Block p A J 1}

variable (C : Return.Cut p A J) (hs : Standard p) (hb : Bent p) (hw : Swept p A)

namespace Bridge
variable {I : Marks p} (Z : Bridge p A J I)

open Incidence


variable {a₀ b₀ c₀ : Fin k}

include C in
theorem triple_first (h : Separated I a₀ b₀ c₀) (ht : t ≠ 1/3)
    (hx : Z.score t 0 x (Z.colY a₀) ≠ 0) : Triple (Z.score t 0) x := by
  let u := (1-2*t) • (Z.colX a₀ + Z.colX b₀ + Z.colX c₀)
  let F := fun i ↦ u - (2-6*t) • Z.colX i
  have ht' : 2-6*t ≠ 0 := by intro e; apply ht; linarith only [e]
  have ha (i) (hi : i ≠ I.b) (j) (hj : j ≠ I.b) :
      Z.score t 0 (Z.colX i) (Z.colY j) =
        (if keyRow p I.a I.b i ≠ keyRow p I.a I.b j then 1 else 0) - 2*t :=
    Z.score_col C hi hj t
  refine triple_of_probes (a:=F b₀) (b:=F c₀) (v:=Z.colY b₀) (w:=Z.colY c₀) hx
    ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [F,u,map_sub,map_add,map_smul,_root_.sub_apply,
      _root_.add_apply,_root_.smul_apply,smul_eq_mul,
      ha _ h.one _ h.one,
      ha _ h.one _ h.two,
      ha _ h.one _ h.three,
      ha _ h.two _ h.one,
      ha _ h.two _ h.two,
      ha _ h.two _ h.three,
      ha _ h.three _ h.one,
      ha _ h.three _ h.two,
      ha _ h.three _ h.three,
      h.ab,h.ac,h.bc,h.ab.symm,h.ac.symm,h.bc.symm,ne_eq,not_true_eq_false,not_false_eq_true,
      ↓reduceIte]
  all_goals first | ring1 | (apply ne_of_eq_of_ne _ ht'; ring)

end Bridge

end Mosaic

end PMix.Fixed
