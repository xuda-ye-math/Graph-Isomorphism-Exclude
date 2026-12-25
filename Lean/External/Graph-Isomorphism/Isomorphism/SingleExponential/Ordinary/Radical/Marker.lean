module

public import Isomorphism.SingleExponential.Ordinary.Radical.Frame
public import Isomorphism.Quartic.Affine.Height.Rates.Result
public import Isomorphism.Quartic.Affine.Recognize.Candidates
public import GIMachine.First.Affine.Chart.Locate.Result

@[expose] public section

/-!
# Choosing the shorter-orbit atom on the RAM

Expose the input component using its numerator and denominator. The
binary order test and the profile recognizer compute its alternating
degree or zero. Only a positive result invokes the selector that
locates and lifts a three-cycle.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical.Orbit

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Service GI.Vector.Homogeneous.Split
open GI.RAM.First.Quartic.Inflation.Affine.Height

open GI.Tables.Fixed.Recognition
open GI.Quartic.Large.Linear.Engine.Order (binary_order)

def markerSelector : Atom.General.Selector where
  accept v _ s hs d y :=
    ∃ hm : Affine.Chart.Locate.Natural v.G d, (locate v.D s hs hm).marker = y
  compute v _ s hs d y hy hn hg hd := by
    choose hm he using hy
    apply Word.congr (Affine.Chart.Locate.compute Affine.Chart.Locate.candidatesComputer
      v s hs d hm hn hg hd)
    intro i
    exact congrArg (fun g => (Codec.permutation _).put ((v i).act g)) (he i)

theorem Frame.marked_small (u : Frame) (ha : SimpleAt u.input.value)
    (hp : Group.IsPerfect (Atoms.hull u.input.value)) (h : u.input.degree ha hp = 0) :
    u.input.marked ha hp = u.a :=
  congrArg (fun g : u.input.descend.source => g.val.val) (u.input.picked_small ha hp h)

namespace Visible

variable {α : Type} {Γ : Context α} {u : α → Frame} (h : Visible Γ u)
    (ha : ∀ i, SimpleAt (u i).input.value)
    (hp : ∀ i, Group.IsPerfect (Atoms.hull (u i).input.value))

include h

set_option maxHeartbeats 1000000 in
theorem recognized_degree :
    Num Γ (fun i => (u i).input.degree (ha i) (hp i)) := by
  let z := fun i => (u i).child.child
  let E := fun i => (u i).input.exposed (ha i) (hp i)
  have : ∀ i, IsSimpleGroup (z i).Q := fun i => (u i).input.simple (ha i) (hp i)
  have : ∀ i, IsSimpleGroup (Enumerate.view (E i)).G :=
    fun i => (u i).input.exposed_simple (ha i) (hp i)
  have : ∀ i, Group.IsPerfect (Enumerate.view (E i)).G :=
    fun i => (u i).input.exposed_perfect (ha i) (hp i)
  have hw := Enumerate.presentation (Γ := Γ) (fun i => (z i).v)
    (fun i => (z i).s) (fun i => (z i).full)
    (T := fun i => (z i).Q) (fun i => (z i).π) (fun i => (z i).onto)
    (fun i => (z i).t) (fun i => (z i).ker)
    h.child.child.degree h.child.child.roots h.child.child.lower
  exact recognized binary_order (trials binary_order) profiles
    (fun i => Enumerate.view (E i)) (fun i => (E i).gens) (fun i => (E i).generated)
    (Labels.readNat hw).1 (Labels.readNat hw).2

set_option maxHeartbeats 800000 in
theorem selected (hn : ∀ i, (u i).input.degree (ha i) (hp i) ≠ 0) :
    Scan.Table Γ (fun i => (u i).v.act ((u i).input.marked (ha i) (hp i))) := by
  let z := fun i => (u i).child.child
  let y := fun i => ((u i).input.found (ha i) (hp i) (hn i)).marker
  have : ∀ i, IsSimpleGroup (z i).Q := fun i => (u i).input.simple (ha i) (hp i)
  have ht := Atom.General.select markerSelector (Γ := Γ) (fun i => (z i).v)
    (fun i => (z i).s) (fun i => (z i).full)
    (T := fun i => (z i).Q) (fun i => (z i).π) (fun i => (z i).onto)
    (fun i => (z i).t) (fun i => (z i).ker)
    (fun i => (u i).input.degree (ha i) (hp i)) y
    (fun i => ⟨⟨_,((u i).input.natural (ha i) (hp i) (hn i)).1,le_rfl,
      ((u i).input.natural (ha i) (hp i) (hn i)).2⟩,rfl⟩)
    h.child.child.degree h.child.child.roots h.child.child.lower (h.recognized_degree ha hp)
  apply Word.congr ht
  intro i
  exact congrArg (fun g : (u i).input.descend.source =>
    (Codec.permutation _).put ((u i).v.act g.val.val))
    ((u i).input.picked_large _ _ (hn i)).symm

set_option maxHeartbeats 800000 in
theorem marked :
    Scan.Table Γ (fun i => (u i).v.act ((u i).input.marked (ha i) (hp i))) := by
  apply cases_word (P := fun i => (u i).input.degree (ha i) (hp i) = 0)
    (bit_isZero (h.recognized_degree ha hp))
  · apply Word.congr (h.reindex Subtype.val).seed
    intro i
    exact congrArg (fun g => (Codec.permutation _).put ((u i.val).v.act g))
      ((u i.val).marked_small (ha i.val) (hp i.val) i.property).symm
  exact (h.reindex Subtype.val).selected (fun i => ha i.val) (fun i => hp i.val)
    (fun i => i.property)

end Visible

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical.Orbit

