module

public import PCoeff.PacketIndex

/-! # A representative for each realized packet prefix -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
open Return Radial Radial.Plant PMix.SectionMap PMix.Marker PMix.Fixed.Pencil
open Thread Thread.Wings Peak PMix.Lineage Tape
variable {p n m : ℕ} {π : Equiv.Perm (Fin (p+2))} {S : Shining π}
  {x y z v f τ : Space (p+2)} {s t u a c d D R M δ K L T : ℝ} {i j : Fin (p+2)}

open Incidence
namespace Bridge
variable (Z : Shaft S) (W : Wings S K L T n) {ε : ℝ}
  {X Y : Set (Space (p+2))} {μ ν : Measure (Space (p+2))}

open PMix.Wedge
variable {q : Box S} {v₀ w₀ : Row S.base.dim} {j e : ℕ}

open PMix.Window.Gate Real
variable {H : ℤ → Box S} {β : ℝ}

open PMix.Tree Deck Pressure
variable {ι η : Type} [Fintype ι] [Fintype η] {ρ : ℝ}
   (P : Pack (gauge S.cut S.margin) K ρ n ι η) {w : List (ι ⊕ η)}


theorem counted (hK : 0 < K) (hi : ∀ i, ∃ a, W.item i = P.item a) (j : ℕ) :
    Nonempty (Representatives W (Pack.entropy (gauge S.cut S.margin) K) j) := by
  let s := listIndex W P j
  have hs (w : s) := (index_iff W P |>.mp w.property).2
  choose Y hY hclip using hs
  refine ⟨⟨s,fun w ↦ Pack.cone (P.join w.val),Y,
    fun _ ↦ Pack.cone_open S.cut _,hY,index_bound W P hK j,?_,?_⟩⟩
  · intro μ hμ hm
    rw [Finset.sum_coe_sort s (fun w ↦ μ.real (Pack.cone (P.join w)))]
    exact P.budget S.cut hm _ fun _ h ↦ ((index_iff W P).mp h).1
  intro H h t ht
  obtain ⟨ω,_,ha⟩ := h false
  choose f hf using hi
  let w := (word ω j).map f
  have he : clip H 1 j = w.map P.item := by
    have hh := ha.clip_read 0 j
    simpa only [startAt,Bool.false_eq_true,ite_false,Nat.cast_zero,add_zero,
      LocalTest.readWord,Window.segment,zero_add,w,List.map_map,← show W.item = P.item ∘ f
        from funext hf] using hh
  let b : s := ⟨w,(index_iff W P).mpr ⟨by simp [w],H,h,he⟩⟩
  exact ⟨b,seen_prefix P he ht,he.trans (hclip b).symm⟩

end Bridge

end Mosaic

end PMix.Fixed
