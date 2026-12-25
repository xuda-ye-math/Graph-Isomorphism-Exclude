module

public import GIReduce.Bound.Height.AlignedTables.Comparison
public import GIReduce.Bound.Height.Joined.Pair

@[expose] public section

/-!
# Initial comparison of the two independent covers

All point names are active. Each side supplies a separate kernel
patch for every row. The decoded answer contains the two original
cover values, with the prescribed right multiplier on the second.
-/

namespace GI.Faithful.Linked.Presented

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (x : Presented d m s k n G Q)

def window : Window Q k n where
  rows := x.P.rows
  owner := x.P.owner
  active _ := true

def hullPanel : Panel x.window x.P.hull where
  top := x.P.read
  onto := x.P.read_onto
  action := x.P.value
  moves g p _ := ⟨rfl,x.P.value_moves g p⟩
  unused _ _ h := (h rfl).elim

theorem hull_complete : x.hullPanel.Complete := by
  intro i g hg
  let y : x.P.read.ker := ⟨g,hg⟩
  let w := x.P.patch i y
  refine ⟨w.val,w.property,?_,?_⟩
  · intro p hp
    change x.P.value (g*w.val⁻¹) p = p
    have hq : x.P.owner ((x.P.value w.val)⁻¹ p) = i := by
      have h := x.P.value_moves w.val⁻¹ p
      rw [map_inv,map_inv,show x.P.read w.val = 1 from w.property,inv_one,map_one] at h
      exact h.trans hp
    rw [map_mul,map_inv,Equiv.Perm.mul_apply,← x.P.patch_inside i y hq]
    exact (x.P.value w.val).apply_symm_apply p
  intro j hj p hp
  have hn : j ≠ i := by
    rintro rfl
    exact hj (fun _ _ => Iff.rfl)
  exact x.P.patch_outside i y (fun he => hn (hp.symm.trans he))

namespace Side

variable {x} (A B : x.Side)

abbrev initialPanel : Panel x.window A.projection.hull := A.presented.hullPanel

abbrev initialInput := A.initialPanel.paired B.initialPanel A.presented.enlargement
  B.presented.enlargement x.numbered

theorem initial_join (u : Perm n) :
    (fun g => (A.initialPanel.Pairs B.initialPanel).subtype g * 1) ''
      A.initialPanel.Joined B.initialPanel 1 u = A.equality B u := by
  ext p
  constructor
  · rintro ⟨g,hg,rfl⟩
    simp only [mul_one]
    exact ⟨g.property,(mul_one _).symm.trans hg⟩
  intro hp
  exact ⟨⟨p,hp.1⟩,(mul_one _).trans hp.2,mul_one p⟩

end Side
end GI.Faithful.Linked.Presented

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Faithful.Linked

variable {d a : ℕ} {j : Internal d} {F : Frame j}
    (x : F.RowSource) (ord : Simple.ExceptionalOrder.{0} d a)
    (A B : (x.presented true).Side) (u : Perm (F.markCount true))

include ord in
theorem initial_displayed : (A.initialInput B).Displayed F a :=
  x.comparison_displayed ord _ _ _ _ _ (by omega) rfl x.top_order

noncomputable def initialTrial : Trial F a (A.Product B)
    ((F.degree + F.markCount true) + (F.degree + F.markCount true)) :=
  A.initialPanel.trial B.initialPanel _ _ _ (x.initial_displayed ord A B)
    1 u (A.covers B) (A.initialPanel.Pairs B.initialPanel).subtype 1

theorem initial_exact : (x.initialTrial ord A B u).Exact (A.equality B u) := by
  rw [← A.initial_join B u]
  exact A.initialPanel.trial_exact B.initialPanel _ _ _ (x.initial_displayed ord A B)
    1 u (A.covers B) _ _ A.presented.hull_complete B.presented.hull_complete
    (fun _ _ => rfl) (fun _ h => (h rfl).elim)

end GI.Faithful.Ordinary.Frame.RowSource
