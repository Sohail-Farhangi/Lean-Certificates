module

public import PMix.FavorableAtlas
public import PMix.AtlasStage

/-! # Geometric information on a whole sequence of actual charts -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy PMix.SectionMap Matrix Set
open scoped Matrix
namespace PMix.Reversal.Atlas

variable {n : ℕ} (U : Atlas n) (ω : ℕ → Fin U.L.m) (b : ℕ)

theorem tail_order (hU : Favorable U.M) {i j : Fin (n+2)} (h : i < j)
    (hj : j < Fin.last (n+1)) : U.tail ω b j < U.tail ω b i := by
  have ht : U.tail ω b ∈ Rauzy.slice U.M.B := U.tail_mem ω b
  obtain ⟨y,hy,he⟩ := ht.1
  rw [← he]
  exact hU.order y hy i j h hj

theorem width_order (hU : Favorable U.M) {i j : Fin (n+2)} (h : i < j)
    (hj : j < Fin.last (n+1)) : (U.stage ω b).width j < (U.stage ω b).width i := by
  have hr := inv_pos.mpr ((U.route_walk ω b).mass_pos (U.tail_norm ω b))
  exact mul_lt_mul_of_pos_left (U.tail_order ω b hU h hj) hr

theorem ends (i : Fin U.L.m) :
    ∃ w, Walk (reversal (n+1)) w (reversal (n+1)) ∧ U.path [i] = w ++ U.M.A := by
  let z : U.M.sectionMap.Words U.d := U.L.label i
  change ∃ w, Walk (reversal (n+1)) w (reversal (n+1)) ∧
    expand (show List U.M.Letter from z.val) ++ [] = w ++ U.M.A
  rw [List.append_nil]
  obtain ⟨v,hv⟩ := z
  have hw (v : List U.M.Letter) :
      Walk (reversal (n+1)) (expand v) (reversal (n+1)) := by
    induction v with
    | nil => exact .nil _
    | cons i v ih =>
      exact (segment_walk U.M.left U.M.right i.property.1).append ih
  have hd := U.hd
  change List U.M.Letter at v
  induction v using List.reverseRecOn with
  | nil => exact False.elim (Nat.ne_of_lt hd hv)
  | append_singleton v j _ =>
    refine ⟨_,(hw v).append (U.M.right.append j.property.1),?_⟩
    simp [expand,Rauzy.segment,List.append_assoc]

theorem height_room (hU : Favorable U.M) :
    ∃ a D, Vertices (height U.family.A U.family.initialHeight ω (b+1)) a ∧
      Roof.Room (n+2) a D := by
  obtain ⟨w,hw,h⟩ := U.ends (ω b)
  have he : U.route ω (b+1) = U.route ω b ++ w ++ U.M.A := by
    rw [route,word,show U.path (word ω b ++ [ω b]) = U.path (word ω b) ++ U.path [ω b]
      from List.flatMap_append,h,route]
    simp only [List.append_assoc]
  rw [U.route_height,he,product_append,← vecMul_vecMul]
  exact hU.rise _ (Roof.pull ((U.route_walk ω b).append hw).positiveColumns (fun _ ↦ one_pos))

end PMix.Reversal.Atlas
