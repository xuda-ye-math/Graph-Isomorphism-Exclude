module

public import Isomorphism.First.Quartic.Ordinary.RowMarks.Alphabet.Catalogue

@[expose] public section

/-!
# Membership in the regular alphabet

The regular traversal used by the alphabet is the bounded element
listing in the same generator order. Each mark is a singleton, so a
single comparison suffices after looking up its representative.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks.Catalogue

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Service
open GI.Faithful GI.Faithful.Rows GI.Tables.Fixed.Recognition
open GI.RAM.First.Quartic.Inflation.Affine.Height

variable (x : Catalogue)

abbrev roster := Service.elements x.s x.order

theorem roster_size : Nat.card (listGroup x.s) ≤ x.order := (x.v.D.order_eq x.s).ge

theorem roster_mem (t : x.v.G) : t ∈ x.roster :=
  (Service.elements_iff x.s x.roster_size t).mpr (x.hs.symm ▸ Subgroup.mem_top _)

theorem points_regular (h : x.degree = 0) :
    x.alpha.points = x.roster.map (fun t => {t}) := by
  have e := x.small_iff.mp h
  unfold alpha Alphabet.compute
  split
  · rfl
  rename_i k he
  cases e.symm.trans he

def regular_index (h : x.degree = 0) (k : x.alpha.Index) : Fin x.roster.length :=
  k.cast ((congrArg List.length (x.points_regular h)).trans (List.length_map _))

theorem regular_value (h : x.degree = 0) (k : x.alpha.Index) :
    x.alpha.points.get k = {x.roster.get (x.regular_index h k)} := by
  have e := List.getElem_of_eq (x.points_regular h) k.isLt
  rw [List.getElem_map] at e
  exact e

variable {α : Type} {Γ : Formula.Context α} {x : α → Catalogue}

namespace Data

variable (r : Data Γ x)

include r

theorem roster :
    Shown Γ (fun i => (x i).v) (fun i => (x i).roster) :=
  Atom.Probe.Regular.elements (fun i => (x i).v) (fun i => (x i).s)
    (fun i => (x i).order) r.length r.gens r.order (fun i => (x i).roster_size)

theorem regular_member (h : ∀ i, (x i).degree = 0)
    (k : ∀ i, (x i).alpha.Index) (hk : Num Γ (fun i => (k i).val))
    (g : ∀ i, (x i).v.G) (hg : Scan.Table Γ (fun i => (x i).v.act (g i))) :
    Num Γ (fun i => bit (g i ∈ (x i).alpha.points.get (k i))) := by
  let t := fun i => (x i).regular_index (h i) (k i)
  have ht := Atom.Probe.get (l := fun i => (x i).roster) (f := fun i => (x i).v.act)
    r.roster r.length (i := t) hk
  apply (Profile.equal (v := fun i => (x i).v) (x := g)
    (y := fun i => (x i).roster.get (t i)) r.length hg ht).congr
  intro i
  rw [(x i).regular_value (h i),Finset.mem_singleton]

end Data
end GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks.Catalogue
