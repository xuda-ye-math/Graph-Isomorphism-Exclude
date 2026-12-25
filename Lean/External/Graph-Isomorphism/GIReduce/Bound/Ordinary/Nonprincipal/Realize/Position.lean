module

public import GIReduce.Bound.Ordinary.Nonprincipal.Conjugation
public import GIReduce.Vector.Affine.Principal.InnerAction

@[expose] public section

/-!
# Numbered simple positions in one kernel orbit

The restricted action uses the same labels and transporters as the
perfect seed. Number the positions by filtering the computed label
list. The top kernel alone acts transitively on the resulting list.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Subgroup

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)

abbrev OrbitPosition := {j : w.Index // w.orbitOf s j = O}

def firstPosition : w.OrbitPosition s O := ⟨w.orbitRep s O,w.orbitRep_spec s O⟩

def positionList : List (w.OrbitPosition s O) :=
  w.points.filterMap fun j => if h : w.orbitOf s j = O then some ⟨j,h⟩ else none

theorem positionList_complete (j : w.OrbitPosition s O) : j ∈ w.positionList s O :=
  List.mem_filterMap.mpr ⟨j.val,w.complete _,dite_eq_left j.property⟩

def positionCount := (w.positionList s O).dedup.length

def positionRank : w.OrbitPosition s O ≃ Fin (w.positionCount s O) where
  toFun j := ⟨_,List.idxOf_lt_length_of_mem (List.mem_dedup.mpr (w.positionList_complete s O j))⟩
  invFun := (w.positionList s O).dedup.get
  left_inv _ := List.idxOf_get _
  right_inv j := Fin.ext (List.get_idxOf (List.nodup_dedup _) j)

theorem positionCount_eq : w.positionCount s O = Nat.card (w.OrbitPosition s O) :=
  (Nat.card_fin _).symm.trans (Nat.card_congr (w.positionRank s O).symm)

theorem positionCount_pos : 0 < w.positionCount s O :=
  Nat.zero_lt_of_lt ((w.positionRank s O (w.firstPosition s O)).isLt)

theorem positionCount_le : w.positionCount s O ≤ w.points.length := by
  rw [w.positionCount_eq]
  exact (Nat.card_le_card_of_injective _ (Subtype.val_injective (p := fun j => w.orbitOf s j = O))).trans_eq
    ((Nat.card_congr w.index).trans (Nat.card_fin _))

def positionAction : RightAction (w.OrbitStab s O) (w.OrbitPosition s O) where
  act j g := ⟨w.labels.act j.val g.val,by
    rw [w.orbit_move,j.property]
    exact g.property⟩
  act_one j := Subtype.ext (w.labels.act_one j.val)
  act_mul j g h := Subtype.ext (w.labels.act_mul j.val g.val h.val)

theorem position_move (j : w.OrbitPosition s O) (g : w.OrbitStab s O) :
    ((w.positionAction s O).act j g).val = w.labels.act j.val g.val := rfl

theorem positions_transitive (j k : w.OrbitPosition s O) :
    ∃ g : w.OrbitStab s O, g.val ∈ listGroup s ∧ (w.positionAction s O).act j g = k := by
  obtain ⟨g,hg,he⟩ := (w.orbit_eq s _ _).mp (j.property.trans k.property.symm)
  exact ⟨⟨g,w.orbit_fixed s O hg⟩,hg,Subtype.ext he⟩

end GI.Vector.Affine.Job.Seed
