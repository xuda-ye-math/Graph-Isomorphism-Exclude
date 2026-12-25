module

public import GIMachine.Auxiliary.SingleExponential.Components.Comparison
public import GIReduce.Auxiliary.SingleExponential.Operators.Labels

@[expose] public section

/-!
# Numbering the rectangle addresses

Enumerate the left and right primitive idempotents in their prime
splitter orders. Make one orbit scan from a selected pair. The list
of first occurrences gives both a numbering and an actual transporter
to every row of that orbit.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open GI.Auxiliary.SingleExponential.Operators

namespace Comparison

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W]
    [Finite W] (q : Comparison p G X W)

abbrev leftLabels := LabelOrder.values q.bBasis.2
abbrev rightLabels := LabelOrder.values q.aBasis.2
abbrev total := q.leftLabels.length * q.rightLabels.length
abbrev Slot := Fin q.total

def book : q.Address ≃ q.Slot :=
  ((LabelOrder.number q.bBasis.2).prodCongr (LabelOrder.number q.aBasis.2)).trans
    finProdFinEquiv

abbrev atSlot (i : q.Slot) : q.Address :=
  (q.leftLabels.get i.divNat,q.rightLabels.get i.modNat)

theorem atSlot_book (u : q.Address) : q.atSlot (q.book u) = u := by
  let x := (LabelOrder.number q.bBasis.2 u.1,LabelOrder.number q.aBasis.2 u.2)
  let read := fun a : Fin q.leftLabels.length × Fin q.rightLabels.length =>
    (q.leftLabels.get a.1,q.rightLabels.get a.2)
  change read (finProdFinEquiv.symm (finProdFinEquiv x)) = u
  rw [Equiv.symm_apply_apply]
  exact Prod.ext (LabelOrder.get_number _ _) (LabelOrder.get_number _ _)
abbrev enumerate : Fintype q.Address := Fintype.ofFinite _

theorem total_eq : @Fintype.card q.Address q.enumerate = q.total := by
  let : Fintype q.Address := q.enumerate
  exact (Fintype.card_congr q.book).trans (Fintype.card_fin _)

variable [DecidableEq W] (z : q.Address)

def trail : List G :=
  let : Fintype q.Address := q.enumerate
  Sift.orbitReps (motion q.P q.R) z q.gens

def ordered : q.Orbit :=
  let : Fintype q.Address := q.enumerate
  GI.Auxiliary.SingleExponential.Components.Orbit.scan q.P q.R q.gens q.top z

theorem seed : z ∈ (q.ordered z).list.points :=
  let : Fintype q.Address := q.enumerate
  Tables.Roster.center (motion q.P q.R) q.gens q.top z

theorem trail_eq :
    Sift.stages (motion q.P q.R) z q.gens q.total = q.trail z := by
  rw [← q.total_eq]
  rfl

theorem trail_length : (q.trail z).length ≤ q.total := by
  let : Fintype q.Address := q.enumerate
  exact (Sift.orbitReps_length (motion q.P q.R) z q.gens).trans_eq q.total_eq

private theorem scan_points (P R : Family (ZMod p) G W)
    [Fintype (GI.Auxiliary.SingleExponential.Components.Address P R)]
    (l : List G) (hl : listGroup l = ⊤)
    (t : GI.Auxiliary.SingleExponential.Components.Address P R) :
    (GI.Auxiliary.SingleExponential.Components.Orbit.scan P R l hl t).list.points =
      (Sift.orbitReps (motion P R) t l).map ((motion P R).act t) := rfl

theorem ordered_points :
    (q.ordered z).list.points = (q.trail z).map ((motion q.P q.R).act z) := by
  let : Fintype q.Address := q.enumerate
  unfold ordered trail
  exact scan_points q.P q.R q.gens q.top z

theorem rows_eq : (q.ordered z).count = (q.trail z).length := by
  rw [Orbit.count,q.ordered_points,List.length_map]

abbrev carrier (j : (q.ordered z).Index) : G := (q.trail z).get (j.cast (q.rows_eq z))

theorem carrier_eq (j : (q.ordered z).Index) :
    (motion q.P q.R).act z (q.carrier z j) = (q.ordered z).addr j := by
  have he {A B : Type} {l : List A} {r : List B} (f : A → B) (e : r = l.map f)
      (hl : r.length = l.length) (i : Fin r.length) :
      f (l.get (i.cast hl)) = r.get i := by
    subst r
    simp only [List.get_eq_getElem,List.getElem_map,Fin.val_cast]
  exact he _ (q.ordered_points z) (q.rows_eq z) j

end Comparison
end GI.RAM.Auxiliary.SingleExponential.Components
