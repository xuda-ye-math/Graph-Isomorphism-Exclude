module

public import GIReduce.LogSquared.Coordinates.LinearLayout

@[expose] public section

/-!
# Numbering the disjoint regular domains from the local lists
-/

namespace GI.LogSquared.Coordinates


/-- Positions are supplied in the same order for scanning, lifting and encoding. -/
structure ChartOrder (X : Type) where
  positions : List X
  complete : ∀ x, x ∈ positions
  distinct : positions.Nodup

theorem ChartOrder.card {X : Type} [Fintype X] (o : ChartOrder X) :
    o.positions.length = Fintype.card X := by
  classical
  have h : o.positions.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun x => List.mem_toFinset.mpr (o.complete x)
  rw [← List.toFinset_card_of_nodup o.distinct,h,Finset.card_univ]

noncomputable section
namespace ChartNumber
open GI.Position.Batches.Mixed

variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]
    (A : Layout G X ι) {w : ι → ℕ}
    (D : ∀ i, LinearChart (A.locals i) (w i))

def localRows (x : X) : List (A.locals (A.color x)) :=
  let d := D (A.color x)
  d.elements.rows.map d.project

omit [DecidableEq X] in
theorem full (x : X) (g : A.locals (A.color x)) : g ∈ localRows A D x := by
  obtain ⟨a,rfl⟩ := (D (A.color x)).onto g
  exact List.mem_map_of_mem ((D (A.color x)).elements.all a)

variable [DecidableEq G] (o : ChartOrder X)

def rows := (A.points o.positions (localRows A D)).dedup

theorem complete (x : A.Point) : x ∈ rows A D o :=
  List.mem_dedup.mpr ((A.domain _ _ o.complete
    (full A D)).complete x)

def number : A.Point ≃ Fin (rows A D o).length where
  toFun x := ⟨_,List.idxOf_lt_length_of_mem (complete A D o x)⟩
  invFun := (rows A D o).get
  left_inv _ := List.idxOf_get _
  right_inv i := Fin.ext (List.get_idxOf (List.nodup_dedup _) i)

def perm : A.ambient →* Equiv.Perm (Fin (rows A D o).length) :=
  (number A D o).permCongrHom.toMonoidHom.comp A.mixedAction.toPerm

theorem faithful : Function.Injective (perm A D o) :=
  (number A D o).permCongrHom.injective.comp A.mixed_faithful

theorem length {u r p : ℕ} [Finite G] (h : LinearLayout A w u r p) :
    (rows A D o).length ≤ u * 2^(r^2) := by
  have hc := Nat.card_congr (number A D o)
  rw [Nat.card_fin] at hc
  exact hc.ge.trans h.degree

end ChartNumber
end
end GI.LogSquared.Coordinates
