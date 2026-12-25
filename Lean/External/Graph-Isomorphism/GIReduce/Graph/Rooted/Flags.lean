module

public import GIReduce.Graph.Rooted.Picture

@[expose] public section

/-!
# Recovering flags from the input labels

A flag is a selected cell of the square adjacency matrix. For a fixed
old vertex it can also be numbered by the column alone. A representative
at a new endpoint is the incident flag with least old label.
-/

namespace GI.Graph.Rooted.Picture

variable {V : Type} {G : SimpleGraph V} {R : Set V} {k : ℕ} {label : V → ℕ}
    {p : Picture}

def source (p : Picture) (i : ℕ) := row p.order (p.arcs.select i)

def target (p : Picture) (i : ℕ) := col p.order (p.arcs.select i)

def representative (p : Picture) (j : ℕ) :=
  p.arcs.rank (cell p.order ((p.parents j).select 0) j)

namespace Represents

variable (h : p.Represents G R k label)

include h

theorem fiber_iff (a : explored G R k) {j : ℕ} (hj : j < p.order) :
    (p.fiber (label a.val)).mask j = 1 ↔
      ∃ y : frontier G R k, G.Adj a.val y.val ∧ label y.val = j := by
  change (if p.old j = 1 then 0 else p.adj (label a.val) j) = 1 ↔ _
  constructor
  · intro e
    split at e
    · contradiction
    rename_i ne
    obtain ⟨v,hv,rfl⟩ := (h.edge _ _ hj).mp e
    exact ⟨⟨v,outside_neighbor a v hv ((h.old_iff v).not.mp ne)⟩,hv,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    rw [ite_eq_right ((h.old_iff y.val).not.mpr y.property.2)]
    exact (h.adj _ _).mpr hy

theorem fiber (a : explored G R k) :
    (p.fiber (label a.val)).Shows (fun f : FlagsAt a => label (endpoint f.val).val) := by
  refine ⟨fun f g e => Subtype.ext (flag_ext (f.property.trans g.property.symm)
    (Subtype.ext (h.inj e))), fun f => h.lt _, fun j hj => ?_⟩
  rw [h.fiber_iff a hj]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨⟨⟨(a,y),hy⟩,rfl⟩,rfl⟩
  · rintro ⟨f,rfl⟩
    have e := flag_adj f.val
    rw [f.property] at e
    exact ⟨endpoint f.val,e,rfl⟩

theorem arc_source (f : Flag G R k) :
    row p.order (arcLabel p.order label f) = label (origin f).val :=
  row_cell (h.lt _) (h.lt _)

theorem arc_target (f : Flag G R k) :
    col p.order (arcLabel p.order label f) = label (endpoint f).val :=
  col_cell (h.lt _) (h.lt _)

theorem arcs : p.arcs.Shows (arcLabel (G := G) (R := R) (k := k) p.order label) := by
  refine ⟨?_, fun f => cell_lt (h.lt _) (h.lt _), fun i hi => ?_⟩
  · intro f g e
    have a := congrArg (row p.order) e
    have b := congrArg (col p.order) e
    rw [h.arc_source, h.arc_source] at a
    rw [h.arc_target, h.arc_target] at b
    exact flag_ext (Subtype.ext (h.inj a)) (Subtype.ext (h.inj b))
  · change (if p.old (row p.order i) = 1 then
        (p.fiber (row p.order i)).mask (col p.order i) else 0) = 1 ↔ _
    constructor
    · intro e
      obtain ⟨hi,hj,eq⟩ := grid (n := p.order) hi
      split at e
      · rename_i ho
        obtain ⟨v,hv,ev⟩ := (h.seen _ hi).mp ho
        rw [← ev] at e
        obtain ⟨y,hy,ey⟩ := (h.fiber_iff ⟨v,hv⟩ hj).mp e
        refine ⟨⟨(⟨v,hv⟩,y),hy⟩, ?_⟩
        change cell p.order (label v) (label y.val) = i
        rwa [ev,ey]
      · contradiction
    · rintro ⟨f,rfl⟩
      rw [h.arc_source, h.arc_target, ite_eq_left ((h.old_iff _).mpr (origin f).property)]
      exact (h.fiber_iff _ (h.lt _)).mpr ⟨endpoint f,flag_adj f,rfl⟩

theorem source (f : Flag G R k) :
    p.source (h.arcs.index f).val = label (origin f).val := by
  rw [Picture.source,h.arcs.select_index,h.arc_source]

theorem target (f : Flag G R k) :
    p.target (h.arcs.index f).val = label (endpoint f).val := by
  rw [Picture.target,h.arcs.select_index,h.arc_target]

theorem parents (y : frontier G R k) :
    (p.parents (label y.val)).Shows
      (fun f : {f : Flag G R k // endpoint f = y} => label (origin f.val).val) := by
  refine ⟨fun f g e => Subtype.ext (flag_ext (Subtype.ext (h.inj e))
    (f.property.trans g.property.symm)), fun f => h.lt _, fun i hi => ?_⟩
  change (if p.old i = 1 then p.adj i (label y.val) else 0) = 1 ↔ _
  constructor
  · intro e
    split at e
    · rename_i ho
      obtain ⟨v,hv,rfl⟩ := (h.seen i hi).mp ho
      exact ⟨⟨⟨(⟨v,hv⟩,y),(h.adj _ _).mp e⟩,rfl⟩,rfl⟩
    · contradiction
  · rintro ⟨f,rfl⟩
    have e := flag_adj f.val
    rw [f.property] at e
    rw [ite_eq_left ((h.old_iff _).mpr (origin f.val).property)]
    exact (h.adj _ _).mpr e

theorem representative [Finite V] (y : frontier G R k) :
    ∃ f : Flag G R k, endpoint f = y ∧ p.representative (label y.val) = (h.arcs.index f).val := by
  obtain ⟨g,hg⟩ := endpoint_surjective y
  let X := {f : Flag G R k // endpoint f = y}
  let : Nonempty X := ⟨⟨g,hg⟩⟩
  have pos : 0 < Nat.card X := Nat.card_pos
  let z : Fin (Nat.card X) := ⟨0,pos⟩
  let f := (h.parents y).index.symm z
  have e : (p.parents (label y.val)).select 0 = label (origin f.val).val :=
    (h.parents y).select_eq z
  refine ⟨f.val,f.property,?_⟩
  rw [Picture.representative,e,h.arcs.index_val,arcLabel,f.property]

end Represents
end GI.Graph.Rooted.Picture
