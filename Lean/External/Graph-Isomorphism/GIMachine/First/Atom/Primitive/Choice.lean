module

public import GIMachine.First.Atom.Route.Iterate

@[expose] public section

/-!
# Routing a primitive action

The probe uses the first two distinct points in the supplied order.
A hit already determines the normal subgroup. On failure the only
request passes to the stabilizer of the first point and deletes that
point from the faithful domain.
-/

noncomputable section

namespace GI.RAM.First.Atom.Route.Primitive

open GI.Service

variable (v : View) [Nontrivial v.G] (s : List v.G) (hs : listGroup s = ⊤)
    (hp : v.D.ρ.Primitive)

def point : v.X :=
  letI := v.D.nontrivial
  v.D.first

def other : {y : v.X // point v ≠ y} :=
  letI := v.D.nontrivial
  v.D.other (point v)

def probe := v.D.probe s (point v) (other v).val

include hs hp in
theorem dense (h : probe v s = none) : Dense v.D.ρ :=
  v.D.probe_none s (point v) (other v).val hs hp (other v).property h

include hs hp in
theorem nontrivial (h : probe v s = none) :
    Nontrivial (v.D.ρ.stabilizer (point v)) :=
  (v.D.ρ.stabilizer _).nontrivial_iff_ne_bot.mpr ((dense v s hs hp h).point_ne _)

include hs in
theorem generated : listGroup (v.D.stab s (point v)) = ⊤ := by
  rw [v.D.stab_eq,hs]
  exact Subgroup.comap_top _

def smaller (h : probe v s = none) : Job :=
  letI := nontrivial v s hs hp h
  child (v.D.puncture (point v)) (v.D.stab s (point v)) (generated v s hs)

def route : Port v.n s.length := by
  if h : probe v s = none then
    refine Port.call (smaller v s hs hp h) ?_ ?_
    · have hlt : Fintype.card {z // z ≠ point v} < Fintype.card v.X :=
        Fintype.card_subtype_lt (not_not.mpr rfl)
      exact hlt.trans_le v.size.le
    exact (v.D.stab_length s (point v)).trans
      ((Nat.pow_le_pow_left v.size.le 2).trans (le_max_right _ _))
  else exact Port.stop

def result := v.D.primitivePiece s hs (recursive (Fintype.card v.X)) hp

def returned (h : probe v s = none) :=
  letI := nontrivial v s hs hp h
  (v.D.puncture (point v)).piece (v.D.stab s (point v)) (generated v s hs)

theorem miss (h : probe v s = none) :
    (result v s hs hp).gens =
      (v.D.densePiece s (point v) (returned v s hs hp h) hs hp (dense v s hs hp h)).gens := by
  unfold result Domain.primitivePiece
  dsimp only
  split
  · rename_i g he
    change probe v s = some g at he
    rw [h] at he
    contradiction
  rfl

theorem hit {g : v.G} (h : probe v s = some g) :
    (result v s hs hp).gens =
      (v.D.minimal _ (v.D.normal_singleton s hs g)
        (v.D.probe_some s (point v) (other v).val hs hp h)).gens := by
  unfold result Domain.primitivePiece
  dsimp only
  split
  · rename_i y he
    change probe v s = some y at he
    cases Option.some.inj (he.symm.trans h)
    rfl
  · rename_i he
    change probe v s = none at he
    rw [h] at he
    contradiction

end GI.RAM.First.Atom.Route.Primitive
