module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Cuts.Conjugate
public import GIMachine.First.Maximal.Numbering

@[expose] public section

/-!
# Comparing the maximal partition with its numbered search

Agreement of the ordered point lists gives agreement of the maximal
partition algorithm, including all first choices. The resulting class
numbers use the last-occurrence order in the original list, which is
precisely the quotient numbering used by the split construction.
-/

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    {j : Internal d} {R : Frame j}

open GI.Vector.Homogeneous (Relative)

namespace Core

open GI.RAM.First GI.RAM.First.Image
open GI.Vector.Homogeneous

variable {α β : Type} {Γ : Context α} {x : α → Jobs.Transport.Query}

open GI.Vector.Homogeneous.Relative
open GI.Quartic.Large.Linear.Jobs.Transport (Query)

namespace Cuts

open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.FiniteAlgebra GI.Abelian

variable {q : Jobs.Transport.Query}

open GI.Tables

variable (r : q.A.Restriction)

abbrev relation : Setoid (Point r) :=
  let _ := q.A.indexEq r.B
  r.roster.relation

abbrev label (b : Point r) : Fin r.branch.b :=
  let _ := q.A.indexEq r.B
  r.roster.blocks.label b

def parent (i : Fin r.points.length) := (label r ((address r).symm i)).val

def numbered : Setoid (Fin r.points.length) where
  r i j := relation r ((address r).symm i) ((address r).symm j)
  iseqv := ⟨fun _ => (relation r).refl _,fun h => (relation r).symm h,
    fun h k => (relation r).trans h k⟩

instance numberedDec : DecidableRel (numbered r).r :=
  let _ := q.A.indexEq r.B
  fun i j => r.roster.decidable ((address r).symm i) ((address r).symm j)

theorem agrees (g : q.A.G) (a : Point r) :
    perm r g (address r a) = address r ((action r).toPerm g a) := by
  change address r ((action r).toPerm g ((address r).symm (address r a))) = _
  rw [Equiv.symm_apply_apply]

theorem moved (a : Point r) (g : q.A.G) :
    address r ((action r).act a g) =
      (RightAction.ofPerm (perm r)).act (address r a) g := by
  rw [RightAction.ofPerm_act,← map_inv,agrees,map_inv,(action r).inv_toPerm_apply]

theorem search (i j : Fin r.points.length) :
    (i,j) ∈ GI.Blocks.search (RightAction.ofPerm (perm r)) (List.finRange r.points.length)
      r.roster.generators ↔ numbered r i j := by
  let _ := q.A.indexEq r.B
  let _ := r.roster.finite
  have h := GI.RAM.First.Maximal.Same.search r.roster.generators
    (order r) (moved r) ((address r).symm i) ((address r).symm j)
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at h
  exact h.symm

theorem parent_eq :
    BlockIndex.count (numbered r) = r.branch.b ∧
      GI.RAM.First.Maximal.parent (numbered r) = parent r := by
  let _ := q.A.indexEq r.B
  let f := BlockIndex.code (numbered r) ∘ address r
  have eq (a b : Point r) :
      f a = f b ↔ Quotient.mk r.roster.relation a = Quotient.mk r.roster.relation b := by
    rw [show f a = BlockIndex.code (numbered r) (address r a) from rfl,
      show f b = BlockIndex.code (numbered r) (address r b) from rfl,
      BlockIndex.code_eq,Quotient.eq]
    change relation r ((address r).symm (address r a)) ((address r).symm (address r b)) ↔
      relation r a b
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  have h := Atom.Maximal.same_positions f (Quotient.mk r.roster.relation) eq r.points
  have hd : (r.points.map f).dedup = BlockIndex.distinct (numbered r) := by
    rw [BlockIndex.distinct,BlockIndex.labels,← order,List.map_map]
  rw [hd] at h
  refine ⟨h.1,?_⟩
  funext i
  have hh := h.2 ((address r).symm i)
  simp only [f,Function.comp_apply,Equiv.apply_symm_apply] at hh
  exact hh

end Cuts

end Core

end GI.Quartic.Large.Linear.Jobs.VectorRAM

