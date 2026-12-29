module
public import Covers.Coupler

/-! The error schedule is fixed before choosing the graph sizes. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stages
open Set Topology Filter Function TopologicalSpace Spin Iris Belief Answer Watch
open scoped Quaternion
open Routing Gears Gears.UnitAt Belief.Law

variable {S : Set Profile} {t : ℕ} {r : Specs}

abbrev peakAt (t : ℕ) := Answer.order (t+1)
structure Rate (r : Specs) (p : S) (t : ℕ) (ε : ℝ) where
  hm : r.M t = (up (peakAt t)).val
  hw : r.W t = (up (tip t)).val
  d : ℝ
  pos : 0 < d
  hill : Price (peakAt t) (r.δ t) d
  wire : Price (tip t) (r.δ t) d
  ok : ∀ (l : Torus) (x y : Bud) (s : Coin) (f g : Plug t → Bud),
    dist x y < d → (∀ c, dist (f c) (g c) < d) →
    dist (assemble p t ((l,x,s),f)) (assemble p t ((l,y,s),g)) < ε

theorem schedule {P : Choice S} {ε : ℝ} (A : Accuracy P ε) :
    ∃ r : Specs, Nonempty (∀ t, Rate r (P t) t (A.δ t)) := by
  choose d hd h using fun t => assembly (P t) t (A.pos t)
  choose u hu he using fun t => price (peakAt t) (hd t)
  choose v hv hf using fun t => price (tip t) (hd t)
  let r : Specs := ⟨fun t => (up (peakAt t)).val,fun _ => Subtype.property _,
    fun t => (up (tip t)).val,fun t => min (u t) (v t),fun t => lt_min (hu t) (hv t)⟩
  exact ⟨r,⟨fun t => ⟨rfl,rfl,d t,hd t,he t _ (min_le_left _ _),
    hf t _ (min_le_right _ _),h t⟩⟩⟩

def summit (A : UnitAt r t) (x : Torus) := fuse (peakAt t) (A.hill x)
def band (A : UnitAt r t) (x : Torus) (c : Plug t) := fuse (tip t) (A.wire x c)
def raw (p : S) (A : UnitAt r t) (x l : Torus) (s : Coin) :=
  assemble p t ((l,summit A x,s),band A x)

theorem raw_cont (p : S) (A : UnitAt r t) :
    Continuous (fun z : Torus × Torus × Coin => raw p A z.1 z.2.1 z.2.2) := by
  have hh : Continuous (summit A) := (fuse_cont _).comp A.hill_cont
  have hb : Continuous (band A) := continuous_pi fun c => (fuse_cont _).comp (A.wire_cont c)
  exact (assemble_cont p t).comp (f:=fun z : Torus × Torus × Coin =>
    ((z.2.1,summit A z.1,z.2.2),band A z.1))
    ((continuous_snd.fst.prodMk ((hh.comp continuous_fst).prodMk continuous_snd.snd)).prodMk
      (hb.comp continuous_fst))

end Katznelson.Stages
end
