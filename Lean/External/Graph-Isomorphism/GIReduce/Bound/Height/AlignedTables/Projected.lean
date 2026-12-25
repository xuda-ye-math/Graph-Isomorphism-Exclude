module

public import GIReduce.Bound.Height.AlignedTables.Comparison

@[expose] public section

/-!
# Panels on the computed stabilizer names

The original group, the independent cover and their subgroups
use a common set of names, even if the subgroup has a smaller top.
-/

namespace GI.Faithful.Linked

open Function GI.Height GI.Height.Alignment Subgroup

variable {G H Q V : Type} [Group G] [Group H] [Group Q] [Group V] {d m s k n : ℕ}

def Window.pull (D : Window Q k n) (i : V →* Q) : Window V k n where
  rows := D.rows.comp i
  owner := D.owner
  active := D.active

namespace Panel

variable {D : Window Q k n} (P : Panel D G)

def pull (i : V →* Q) (f : H →* G) (p : H →* V) (hp : Surjective p)
    (he : ∀ g, i (p g) = P.top (f g)) : Panel (D.pull i) H where
  top := p
  onto := hp
  action := P.action.comp f
  moves g x hx := by
    have h := P.moves (f g) x hx
    rw [← he] at h
    exact h
  unused g := P.unused (f g)

def along (f : H →* G) (hp : Surjective (P.top.comp f)) : Panel D H where
  top := P.top.comp f
  onto := hp
  action := P.action.comp f
  moves g := P.moves (f g)
  unused g := P.unused (f g)

def image (f : H →* G) : Panel (D.pull (P.top.comp f).range.subtype) H :=
  P.pull _ f _ (P.top.comp f).rangeRestrict_surjective (fun _ => rfl)

def preimage (U : Subgroup Q) : Panel (D.pull U.subtype) (U.comap P.top) :=
  P.pull _ (U.comap P.top).subtype (P.top.subgroupComap U) (by
    rintro ⟨q,hq⟩
    obtain ⟨g,rfl⟩ := P.onto q
    exact ⟨⟨g,hq⟩,rfl⟩) (fun _ => rfl)

theorem preimage_complete (h : P.Complete) (U : Subgroup Q) : (P.preimage U).Complete := by
  intro i g hg
  have hg' : P.top g.val = 1 := congrArg Subtype.val hg
  obtain ⟨y,hy,hi,hj⟩ := h i g.val hg'
  let v : U.comap P.top := ⟨y,show P.top y ∈ U by rw [hy]; exact U.one_mem⟩
  refine ⟨v,Subtype.ext hy,hi,?_⟩
  intro j hn
  apply hj
  intro he
  apply hn
  exact fun z hz => he z.val (congrArg Subtype.val hz)

end Panel

namespace Presented.Cuts

variable [Finite G] [DecidableEq G] {x : Presented d m s k n G Q} (T : x.Cuts)

noncomputable def window : Window Q k n where
  rows := x.P.rows
  owner := x.P.owner
  active p := decide (T.names.name p = p)

theorem active_iff (p : Fin n) : T.window.active p ↔ T.names.name p = p := decide_eq_true_iff

theorem unused (g : x.P.hull) (p : Fin n) (hp : ¬ T.window.active p) :
    T.action g p = p :=
  T.invariant.action_unused g p (mt (T.active_iff p).mpr hp)

noncomputable def panel : Panel T.window x.P.hull where
  top := x.P.read
  onto := x.P.read_onto
  action := T.action
  moves g p hp := by
    have he := (T.active_iff p).mp hp
    have hh : T.action g p = T.names.name (x.P.value g p) := by
      simpa only [he] using T.action_name g p
    rw [hh]
    exact ⟨(T.active_iff _).mpr (T.names.idempotent _),
      (T.names_owner _).trans (x.P.value_moves g p)⟩
  unused := T.unused

noncomputable def onSource : Panel T.window G := T.panel.along x.P.lift x.P.onto

theorem silent (hd : T.Detected) (i : Fin k) (g : x.P.read.ker) :
    T.panel.Silent i g.val ↔
      Copies.rows x.P g i ∈ centralizer (T.removed i : Set (x.Source i)) := by
  rw [← T.row_iff hd]
  constructor
  · exact fun h p hp => h _ ((T.names_owner p).trans hp)
  intro h p hp
  by_cases ha : T.window.active p
  · change T.action g.val p = p
    simpa only [(T.active_iff _).mp ha] using h p hp
  exact T.unused g.val p ha

theorem silent_source (hd : T.Detected) (i : Fin k) (g : x.P.top.ker) :
    T.onSource.Silent i g.val ↔
      x.P.original.coordinate i g ∈ centralizer (T.removed i : Set (x.Source i)) := by
  have h := T.silent hd i (x.P.prior g)
  rwa [Copies.prior] at h

end Presented.Cuts
end GI.Faithful.Linked
