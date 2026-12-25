module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Insert
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Diagonal

@[expose] public section

/-!
# Kernels and invisible generators of the synchronized chart

The base roots come from the block stabilizer inside the original
kernel. The hidden list comes from the supplied denominator probe.
Their two subtype inclusions do not change any image or list position.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Join

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.First.Affine.Chart

open GI.FiniteAlgebra.Transport

private theorem image_members {G H X : Type} [Group G] (K : Subgroup G) (s : List G)
    (hs : listGroup s = K) (f : K → H) (v : H → X) (w : G → X)
    (he : ∀ g, v (f g) = w g.val) :
    ((asMembers K s hs).map f).map v = s.map w := by
  rw [asMembers,List.map_map,List.map_map]
  apply Eq.trans _ (List.attach_map_val (l := s) (f := w))
  exact List.map_congr_left (fun z _ => he ⟨z.val,_⟩)

namespace Query

variable (q : Query)

abbrev rawRoots := q.child.problem.blockRows q.a.system q.a.base q.child.problem.roots
abbrev fiberRoots := q.child.problem.baseRoots q.a.system q.a.base
abbrev invisible (h : q.a.gate) :=
  q.child.problem.baseHidden q.a.system q.a.base q.a.relations h.2
abbrev copies (l : List q.Fiber) := q.lines.insertAll (labels q.a) (fun _ => l)
abbrev syncList := q.child.problem.syncGens q.a.system q.a.base q.child.pair

theorem roots_eq :
    q.fiberRoots.map q.fiberView = q.rawRoots.map q.localView := by
  let A := q.child.problem
  let i := q.a.base
  let S := q.a.system
  have outer := image_members (A.blockTop S i).ker (A.blockRoots S i) (A.blockRoots_exact S i)
    (A.baseKernel S i).toMonoidHom q.fiberView (fun g => q.localView g.val) (fun _ => rfl)
  have inner := image_members _ q.rawRoots (A.blockRows_roots S i)
    (Subgroup.inclusion (inf_le_right : A.output.ker ⊓ A.fix S i ≤ A.fix S i))
    (fun g => q.localView g.val) q.localView (fun _ => rfl)
  exact outer.trans inner

theorem invisible_eq (h : q.a.gate) :
    (q.invisible h).map q.fiberView = q.a.relations.map (fun g => q.localView g.val) :=
  image_members _ q.a.relations h.2 (q.child.problem.probeMap q.a.system q.a.base)
    q.fiberView (fun g => q.localView g.val) (fun _ => rfl)

theorem syncList_eq :
    q.syncList.map q.chart = q.simultaneousList ++ (q.copies q.fiberRoots).map q.chart := by
  dsimp only [syncList,GI.Vector.Homogeneous.Relative.syncGens]
  rw [List.map_append,List.map_map]
  rfl

end Query

namespace Data

variable {α : Type} {Γ : Formula.Context α} {x : α → Query} (h : Data Γ x)

include h

theorem fiberRoots : PermList Γ (fun a => (x a).fiberRoots.map (x a).fiberView) := by
  have gs := h.rows (fun a => (x a).a.base) h.base (fun a => (x a).child.problem.roots)
    h.parent.roots
  exact Word.congr (h.locals (fun a => (x a).rawRoots) gs)
    (fun a => congrArg (Codec.permutation _).list.put (x a).roots_eq.symm)

theorem invisible (valid : ∀ a, (x a).a.gate) :
    PermList Γ (fun a => ((x a).invisible (valid a)).map (x a).fiberView) := by
  let l := fun a => (x a).a.relations.map (fun g => g.val)
  have gs : PermList Γ (fun a => (l a).map (x a).carrier) := by
    apply Word.congr h.roots
    intro a
    dsimp only [l]
    rw [List.map_map]
    rfl
  apply Word.congr (h.locals l gs)
  intro a
  dsimp only [l]
  rw [List.map_map,(x a).invisible_eq]
  rfl

theorem rootCopies : PermList Γ (fun a =>
    ((x a).copies (x a).fiberRoots).map (x a).chart) :=
  h.insertAll (fun a _ => (x a).fiberRoots)
    (h.liftFin (fun a => (labels (x a).a).length)).fiberRoots

theorem hiddenCopies (valid : ∀ a, (x a).a.gate) : PermList Γ (fun a =>
    ((x a).copies ((x a).invisible (valid a))).map (x a).chart) :=
  h.insertAll (fun a _ => (x a).invisible (valid a))
    ((h.liftFin (fun a => (labels (x a).a).length)).invisible (fun z => valid z.1))

theorem syncList : PermList Γ (fun a => (x a).syncList.map (x a).chart) :=
  Word.congr (h.simultaneousList.append h.rootCopies) (fun a =>
    congrArg (Codec.permutation _).list.put (x a).syncList_eq.symm)

end Data

end GI.Quartic.Large.Linear.Jobs.Join
