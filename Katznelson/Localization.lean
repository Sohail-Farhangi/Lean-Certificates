module
public import Katznelson.Arcs

/-! Localize a reset to the complement of an orbit of cut points.
At the cut points we have not started to contract; hence either
choice of a lift gives exactly the same answer. -/
@[expose] public section
noncomputable section
namespace Katznelson.Sphere
open Spin

variable {m s k : ℕ}

structure LocalReset (s k m : ℕ) (H : Reset m) where
  g : Time → Torus → Spin → Spin
  cont : Continuous (fun x : Time × Torus × Spin => g x.1 x.2.1 x.2.2)
  start : ∀ u x, g 0 u x = H.h 0 x
  finish : ∀ u, active s u = 1 → ∀ x y, g 1 u x = g 1 u y
  equiv : ∀ a : Torus, s • a = 0 → ∀ t u x,
    g t (a+u) (rot (k • a) * x) = rot (m • (k • a)) * g t u x

def raw (H : Reset m) (k : ℕ) (t : Time) (p : Deck s × Time) (x : Spin) :=
  rot (m • (k • p.1.val)) *
    H.h (t * active s (arc p)) (rot (-(k • p.1.val)) * x)

variable (hs : 0 < s) (H : Reset m)
  (hk : ∀ a : Torus, s • a = 0 → (m*m) • (k • a) = 0)

abbrev RawSpace (s : ℕ) := Time × (Deck s × Time) × Spin

theorem raw_cont (k s : ℕ) :
    Continuous (fun x : RawSpace s => raw H k x.1 x.2.1 x.2.2) := by
  have ha : Continuous (fun x : RawSpace s => k • x.2.1.1.val) :=
    continuous_snd.fst.fst.subtype_val.nsmul k
  have hb : Continuous (fun x : RawSpace s => active s (arc x.2.1)) :=
    (active_cont s).comp ((arc_cont _).comp continuous_snd.fst)
  exact (rot_cont.comp (ha.nsmul m)).mul (H.cont.comp
    ((continuous_fst.mul hb).prodMk ((rot_cont.comp ha.neg).mul continuous_snd.snd)))

include hk in
theorem raw_start (t : Time) (p : Deck s × Time) (x : Spin)
    (h : t * active s (arc p) = 0) : raw H k t p x = H.h 0 x := by
  unfold raw
  rw [h,← H.equiv _ (hk _ p.1.property),← mul_assoc,← rot_add,add_neg_cancel,rot_zero,one_mul]

include hk hs in
theorem raw_equal (t : Time) (p q : Deck s × Time) (x : Spin) (h : arc p = arc q) :
    raw H k t p x = raw H k t q x := by
  by_cases h₀ : s • arc p = 0
  · rw [raw_start H hk _ _ _ (by rw [active_zero h₀,mul_zero]),
      raw_start H hk _ _ _ (by rw [← h,active_zero h₀,mul_zero])]
  unfold raw
  rw [arc_unique hs p q h h₀,h]

theorem raw_rotate (k : ℕ) (t : Time) (p : Deck s × Time) (x : Spin)
    (a : Torus) (ha : s • a = 0) :
    ∃ q : Deck s × Time, arc q = a + arc p ∧
      raw H k t q (rot (k • a) * x) = rot (m • (k • a)) * raw H k t p x := by
  let q : Deck s × Time :=
    (⟨a+p.1.val,by rw [smul_add,ha,p.1.property,add_zero]⟩,p.2)
  have eq : arc q = a+arc p := add_assoc _ _ _
  refine ⟨q,eq,?_⟩
  have he : active s (arc q) = active s (arc p) := by
    rw [active,active,eq,smul_add,ha,zero_add]
  unfold raw
  rw [he,show q.1.val = a+p.1.val from rfl,smul_add,smul_add,rot_add,← mul_assoc _ _ x,
    ← rot_add _ (k • a),neg_add_rev,add_assoc,neg_add_cancel,add_zero,mul_assoc]

include hk hs in
theorem localize : Nonempty (LocalReset s k m H) := by
  let π (x : RawSpace s) : Time × Torus × Spin := (x.1,arc x.2.1,x.2.2)
  have hp : Continuous π := continuous_fst.prodMk
    (((arc_cont _).comp continuous_snd.fst).prodMk continuous_snd.snd)
  have hn : Function.Surjective π := by
    rintro ⟨t,u,x⟩
    obtain ⟨p,rfl⟩ := arc_surj hs u
    exact ⟨(t,p,x),rfl⟩
  obtain ⟨g,hg,he⟩ := compact_descent hp hn (raw_cont H k s) (by
    rintro ⟨t,p,x⟩ ⟨v,q,y⟩ h
    simp only [π,Prod.mk.injEq] at h
    obtain ⟨rfl,he,rfl⟩ := h
    exact raw_equal hs H hk t p q x he)
  have hg' (t : Time) (p : Deck s × Time) (x : Spin) :
      g (t,arc p,x) = raw H k t p x := he (t,p,x)
  refine ⟨⟨fun t u x => g (t,u,x),hg,?_,?_,?_⟩⟩
  · intro u x
    obtain ⟨p,rfl⟩ := arc_surj hs u
    exact (hg' 0 p x).trans (raw_start H hk _ _ _ (zero_mul _))
  · intro u hu x y
    obtain ⟨p,rfl⟩ := arc_surj hs u
    simp only [hg',raw,hu,one_mul,H.stop]
  intro a ha t u x
  obtain ⟨p,rfl⟩ := arc_surj hs u
  obtain ⟨q,hq,heq⟩ := raw_rotate H k t p x a ha
  simp only [← hq,hg',heq]

end Katznelson.Sphere
end
