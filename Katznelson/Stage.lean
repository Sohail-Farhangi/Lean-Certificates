module
public import Katznelson.FilmRead
public import Katznelson.FiniteInput

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Spin

variable {m n M P : ℕ} {κ : ℝ} {O : Outer m κ} {I : Inner O n}
    {F : Reducer (Fin P × Bool) I.core.s I.core.tol} {H : Rows n M F.s}

abbrev Speakers (n : ℕ) := Fin n → ℝ

def listen (k : ℕ) (w : Speakers n) := if h : k < n then w ⟨k,h⟩ else 0

def Play {s : ℕ} (O : Outer m κ) (H : Rows n M s)
    (x y : H.Frame × Speakers n) (a : Move n) : Prop :=
  H.Transit x.1 y.1 a ∧ ∀ i, Tracks O.S.P O.S.ν (x.2 i) (y.2 i) (lead a i)

theorem play_layers {z : H.Seed P} {B L : ℕ}
    (hb : 0 < B) (hslow : 1/(B:ℝ) ≤ speed O.top.tol) (hL : 16 ≤ F.tol*L)
    (hz : H.Atlas z (I.D+n*B) (L+16*(n*B)) I.T.ν) :
    Nonempty (Layers I (Play O H)) := by
  obtain ⟨g,hg⟩ := hz
  refine ⟨⟨fun x => H.film_level z B I.D L x.1,fun _ => by unfold Rows.film_level; positivity,
    fun _ => H.film_level_high hb,fun _ _ _ h => (H.film_level_step _ _ _ h.1 hb).trans hslow,
    fun k x i => if i.val < k then g i x.1 else 0,fun k x => listen k x.2,
    fun k x => Rows.film_raw F H z k x.1,?_,?_,?_⟩⟩
  · intro x y a h k _ hx hy i
    refine ⟨0,?_⟩
    by_cases hi : i.val < k
    case neg => simpa [hi,early] using I.T.hn.le
    have ht : (i.val:ℝ)+1 ≤ k := by exact_mod_cast hi
    have hx' : (i.val:ℝ) < H.film_level z B I.D L x.1 := by linarith [(abs_lt.mp hx).1]
    have hy' : (i.val:ℝ) < H.film_level z B I.D L y.1 := by linarith [(abs_lt.mp hy).1]
    simpa [hi,early] using hg i x.1 y.1 (lead a i)
      ⟨H.film_earlier hb hx',H.film_earlier hb hy',a,Or.inl ⟨h.1,rfl⟩⟩

  · rintro x y a ⟨_,h⟩ k _
    unfold listen current
    split
    · exact h _
    refine ⟨0,?_⟩
    simpa using O.S.hn.le
  intro x y a h k _ hx hy
  exact Rows.film_raw_ok F H z hb hL I.core.pos h.1 k hx hy



/-- The period of the auxiliary sliders depends on the outer tolerance but
not on the number of axes. The row periods may depend on both. -/
structure Stage (O : Outer m κ) (n : ℕ) where
  M : ℕ
  hm : 0 < M
  s : ℕ
  H : Rows n M s
  gen : H.V
  onto : ∀ l, ∀ x : H.D l, ∃ k : ℤ, k • gen l = x
  f : H.Frame × Speakers n → Spin
  bound : ∀ x y a, Play O H x y a → dist (f y) (twist m (mult a) * f x) ≤ κ

theorem stage_exists (O : Outer m κ) (hn : 0 < n) : Nonempty (Stage O n) := by
  obtain ⟨r,M₀,hh⟩ := supply κ O
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨I⟩ := inner_exists O n
  have hsp := speed_pos O.top.pos
  obtain ⟨B,hB⟩ := exists_nat_gt (1/speed O.top.tol)
  have hb : (0:ℝ) < B := lt_trans (by positivity) hB
  have hslow : 1/(B:ℝ) ≤ speed O.top.tol :=
    (div_le_iff₀ hb).mpr (by rw [mul_comm]; exact ((div_lt_iff₀ hsp).mp hB).le)
  obtain ⟨P,hP,hg⟩ := Rows.atlas_exists n (I.D+n*B) I.T.hn
  let : NeZero P := ⟨hP.ne'⟩
  obtain ⟨F⟩ := reducer (Fin P × Bool) I.core.order I.core.pos
  obtain ⟨L,hL⟩ := exists_nat_gt (16/F.tol)
  have hl : 16 ≤ F.tol*L := by rw [mul_comm]; exact ((div_lt_iff₀ F.pos).mp hL).le
  obtain ⟨M,hM,hnM,hz⟩ := hg (L+16*(n*B)) (M₀+1)
  obtain ⟨A⟩ := hh n M F.s hn (by omega) hnM F.order
  obtain ⟨z,hz'⟩ := hz F.s A.V
  obtain ⟨U⟩ := play_layers (I := I) (F := F) (by exact_mod_cast hb) hslow hl hz'
  let : IsAddCyclic (A.V.V × A.W) := A.cyc
  obtain ⟨g,hg⟩ := IsAddCyclic.exists_generator (α := A.V.V × A.W)
  refine ⟨⟨M,by omega,F.s,A.V,g.1,?_,U.output,fun _ _ _ h => ?_⟩⟩
  · intro l x
    obtain ⟨k,hk⟩ := hg (Pi.single l x,0)
    refine ⟨k,?_⟩
    simpa using congrArg (fun v : A.V.V × A.W => v.1 l) hk
  exact U.output_ok h

end Katznelson.FiniteRotation
end
