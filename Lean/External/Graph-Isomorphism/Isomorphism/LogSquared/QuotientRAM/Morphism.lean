module

public import Isomorphism.LogSquared.QuotientRAM.Pairing
public import GITheory.Group.Maps.Cover

@[expose] public section

/-! # The graph of a specified homomorphism between permutation quotients -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.QuotientChief
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m : ℕ} (c : Cover (Fin m))

variable {k : ℕ} (d : Cover (Fin k))

/-- The order and multiplicities of the source generators are preserved.
Only lifts of their target images must be added to the two inputs. -/
structure Morphism where
  map : c.denote →* d.denote
  pairs : List (c.group × d.group)
  first : pairs.map Prod.fst = c.generators
  respects : ∀ y ∈ pairs, map (c.project y.1) = d.project y.2

namespace Morphism

def view : Atom.View where
  G := c.group
  X := Fin m
  D := ⟨c.action,c.action_faithful,List.finRange m,List.mem_finRange,List.nodup_finRange _⟩
  n := m
  e := Equiv.refl _
  order := List.map_id _

theorem action : (view c).act = c.group.subtype := by
  change (Equiv.refl (Fin m)).permCongrHom.toMonoidHom.comp c.action.toPerm = _
  rw [Cover.action,RightAction.toPerm_ofPerm]
  rfl

def encode (s : List c.group) := (Codec.permutation m).list.put (s.map c.group.subtype)

variable {c d} (F : Morphism c d)

def input := QuotientChief.input c ++ (QuotientChief.input d ++ encode d (F.pairs.map Prod.snd))

def kernel := c.kernelList d (List.finRange m) (List.finRange k) F.pairs

def image := c.imageList d F.pairs

def lift (y : d.group) := c.mapLift d (List.finRange m) (List.finRange k) F.pairs y

def pull (s : List d.group) := c.pullList d (List.finRange m) (List.finRange k) F.pairs s

theorem kernel_exact : listGroup F.kernel = F.map.ker.comap c.project :=
  LiftSpec.iff_comap.mp (c.kernelList_correct d _ _ _ _ F.first F.respects
    List.mem_finRange List.mem_finRange)

theorem image_exact : listGroup F.image = F.map.range.comap d.project :=
  LiftSpec.iff_comap.mp (c.imageList_correct d _ _ F.first F.respects)

theorem lifted (y : d.group) (hy : d.project y ∈ F.map.range) :
    F.map (c.project (F.lift y)) = d.project y :=
  c.mapLift_correct d _ _ _ _ F.first F.respects List.mem_finRange List.mem_finRange y hy

theorem pulled (s : List d.group) (hs : ∀ y ∈ s, d.project y ∈ F.map.range) :
    listGroup (F.pull s) = ((listGroup (s.map d.project)).comap F.map).comap c.project :=
  LiftSpec.iff_comap.mp (c.pullList_correct d _ _ _ _ F.first F.respects
    List.mem_finRange List.mem_finRange s hs)

end Morphism

end GI.LogSquared.QuotientChief
end
