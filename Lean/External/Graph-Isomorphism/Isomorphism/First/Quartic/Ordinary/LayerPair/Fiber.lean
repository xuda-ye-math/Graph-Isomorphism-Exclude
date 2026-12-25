module

public import Isomorphism.First.Quartic.Ordinary.LayerPair.Packet
public import Isomorphism.First.Quartic.Ordinary.LayerPair.Blocks
public import Isomorphism.First.Quartic.Diagonal.Square

@[expose] public section

/-!
# Pair cosets and the numbered fiber action

All generator lists keep the order of the displayed generators.
Subgroup tags do not affect the permutation tables of their entries.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Pair

noncomputable section

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

variable {α : Type} {Γ : Formula.Context α} {x : α → Input}

open GI.RAM.ShortRead GI.Faithful.Layer

theorem pair_eq (a : Input) (w : GeneratorCoset (a.j.cover.group × a.j.cover.group)) :
    joined (Rows.value a.j.cover.group.subtype w).1 (Rows.value a.j.cover.group.subtype w).2 =
      Pullback.coset (Wreath.square a.j.cover.group.subtype) w := by
  simp only [joined,Rows.value,List.map_map]
  rfl

theorem gather (hx : Given Γ x)
    (w : ∀ i, GeneratorCoset ((x i).j.cover.group × (x i).j.cover.group))
    (hw : Word Γ (fun i => (x i).pair (w i))) :
    Word Γ (fun i => Pullback.coset (Wreath.square (x i).j.cover.group.subtype) (w i)) := by
  let p := fun i => Rows.value (x i).j.cover.group.subtype (w i)
  exact (combine (l := fun i => (p i).1) (r := fun i => (p i).2) hx.size hw).congr
    fun i => pair_eq (x i) (w i)

theorem scatter (hx : Given Γ x)
    (w : ∀ i, GeneratorCoset ((x i).j.cover.group × (x i).j.cover.group))
    (hw : Word Γ (fun i => Pullback.coset (Wreath.square (x i).j.cover.group.subtype) (w i))) :
    Word Γ (fun i => (x i).pair (w i)) := by
  let p := fun i => Rows.value (x i).j.cover.group.subtype (w i)
  exact expand (l := fun i => (p i).1) (r := fun i => (p i).2) hx.size
    (hw.congr fun i => (pair_eq (x i) (w i)).symm)

theorem projected (a : Input) (z : GeneratorCoset a.F.Fiber) :
    Pullback.coset (Wreath.square a.j.cover.group.subtype) (z.project a.F.Fiber.subtype) =
      Pullback.coset a.F.fiberAction z := by
  simp only [Pullback.coset,GeneratorCoset.project,List.map_map]
  rfl

theorem packed (hx : Given Γ x) (z : ∀ i, GeneratorCoset (x i).F.Fiber)
    (hz : Word Γ (fun i => (x i).packed (z i))) :
    Word Γ (fun i => Pullback.coset (x i).F.fiberAction (z i)) :=
  (gather hx (fun i => (z i).project (x i).F.Fiber.subtype) hz).congr
    fun i => projected (x i) (z i)

theorem unpacked (hx : Given Γ x) (z : ∀ i, GeneratorCoset (x i).F.Fiber)
    (hz : Word Γ (fun i => Pullback.coset (x i).F.fiberAction (z i))) :
    Word Γ (fun i => (x i).packed (z i)) :=
  scatter hx (fun i => (z i).project (x i).F.Fiber.subtype)
    (hz.congr fun i => (projected (x i) (z i)).symm)

private theorem lift_eq (a : Input) (l : List (a.j.cover.group × a.j.cover.group))
    (h : listGroup l ≤ a.F.Fiber) :
    (Service.liftList a.F.Fiber l h).map a.F.fiberAction =
      l.map (Wreath.square a.j.cover.group.subtype) := by
  have e := congrArg (List.map (Wreath.square a.j.cover.group.subtype))
    (Service.liftList_map a.F.Fiber l h)
  rw [List.map_map] at e
  exact e

theorem doubled (hx : Given Γ x) (M : ∀ i, Subgroup (x i).j.cover.group)
    (hM : ∀ i, M i ≤ (x i).F.kernel) (s : ∀ i, List (x i).j.cover.group)
    (hs : ∀ i, listGroup (s i) = M i)
    (hsWord : PermList Γ (fun i => (s i).map (x i).j.cover.group.subtype)) :
    PermList Γ (fun i => ((x i).F.doubledList (M i) (hM i) (s i) (hs i)).map
      (x i).F.fiberAction) := by
  apply Word.congr (Diagonal.product (fun i => (x i).j.cover.group.subtype) hx.size
    s s hsWord hsWord)
  intro i
  exact congrArg (Codec.permutation _).list.put (lift_eq (x i) _ _).symm

theorem pairedRels (hx : Given Γ x) (B : ∀ i, Slice (x i).j.base)
    (hs : Word Γ (fun i => (B i).generatorBits)) (hk : ∀ i, (B i).group ≤ (x i).F.kernel) :
    PermList Γ (fun i => ((x i).F.pairedRels (B i) (hk i)).map (x i).F.fiberAction) :=
  doubled hx (fun i => (B i).group) hk (fun i => (B i).gens) (fun i => (B i).generated) hs

theorem synchronized (hx : Given Γ x) :
    PermList Γ (fun i => (x i).j.cover.generators.map fun g =>
      Wreath.square (x i).j.cover.group.subtype (g,g)) :=
  Diagonal.synchronized (fun i => (x i).j.cover.group.subtype) hx.size
    (fun i => (x i).j.cover.generators) (fun _ => id) (fun _ => id)
    hx.generators hx.generators

theorem diagonal (hx : Given Γ x) :
    Word Γ (fun i => Pullback.coset (x i).F.fiberAction (x i).F.diagonalCoset) := by
  apply (Word.append (synchronized hx) (Scan.Table.identity (hx.size.add hx.size))).congr
  intro i
  simp only [Pullback.coset,diagonalCoset,GeneratorCoset.project,List.map_map,map_one]
  rfl

theorem fiberGenerators (hx : Given Γ x) (hm : ∀ i, 0 < (x i).F.m) :
    PermList Γ (fun i => (x i).F.fiberGenerators.map (x i).F.fiberAction) := by
  have second := Diagonal.product (fun i => (x i).j.cover.group.subtype) hx.size
    (fun _ => []) (fun i => (x i).F.generators)
    (PermList.empty (fun i => (x i).j.degree)) (hx.kernel hm)
  apply Word.congr ((synchronized hx).append second)
  intro i
  have e := lift_eq (x i) (x i).F.fiberList (x i).F.fiberList_eq.le
  refine (congrArg (Codec.permutation _).list.put (Eq.trans e ?_)).symm
  rw [Frame.fiberList,List.map_append,List.map_map]
  rfl

end

end GI.Quartic.OrdinaryRAM.Regular.Layers.Pair
