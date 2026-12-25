module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Operator
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Stabilizer
public import GIReduce.Abelian.Types.RegularFrame

@[expose] public section

/-!
# The operator basis of the probe

The probe reuses the kernel generators, with the same order as in the
parent leaf. Their matrices on the type space are calculated by the
stabilizer action. Saturation in this operator algebra gives the exact
spanning rows of the regular module.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent.View

open GI.Faithful GI.Vector.Affine GI.Vector.Affine.Frame.Types

def probe {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {M : GI.Vector.Affine.Frame.{0,0} p P d} {u : M.G →* Perm m}
    (v : View M u) (s : List M.G) (a : Labels M s) :
    View (regularFrame M s a) (u.comp (listGroup s).subtype) where
  e := v.e
  points := v.points
  action g y := v.action g.val y

end GI.RAM.First.Quartic.Inflation.Affine.Descent.View

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Data

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.FiniteAlgebra
open GI.Vector.Affine.Frame.Types GI.Abelian.Types
open scoped IsMulCommutative

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} (h : Data Γ u x)
    (v : ∀ a, Descent.View (M a) (u a))

open GI.FiniteAlgebra.Transport GI.FiniteAlgebra.Solvable

theorem probePerms (s : ∀ i, List (M i).G) (a : ∀ i, Labels (M i) (s i))
    (hr : PermList Γ (fun i => (s i).map (u i))) :
    PermList Γ (fun i => (regularFrame (M i) (s i) (a i)).gens.map
      ((u i).comp (listGroup (s i)).subtype)) := by
  apply Word.congr hr
  intro i
  apply congrArg (Codec.permutation _).list.put
  change _ = (asMembers (listGroup (s i)) (s i) rfl).map (fun g => u i g.val)
  rw [asMembers,List.map_map]
  exact (List.attach_map_val (l := s i) (f := u i)).symm

variable [∀ i, DecidableEq (P i)]
    (s : ∀ i, List (M i).G) [∀ i, (listGroup (s i)).Normal]
    (hs : ∀ i, (M i).action.Simple) (hn : ∀ i, 0 < (M i).dimension)
    (a : ∀ i, Labels (M i) (s i))
    (recording : Principal.Recorded Γ u (fun i => componentRestriction (M i) (s i)
      (hs i) (hn i) (a i)))

include recording

theorem probeWidth : Num Γ (fun i => (regularFrame (M i) (s i) (a i)).coords.tests.length) :=
  Operators.width (p := p) (G := fun i => ↥(listGroup (s i))) (V := fun i => ↥(part (a i)))
    (fun i => component (a i)) (fun i => (M i).partCoords (a i))
    recording.child.width recording.child.basis

theorem probeOne : Word Γ (fun i => Elimination.row
    (regularFrame (M i) (s i) (a i)).coords.tests (1 : (component (a i)).operators)) :=
  Operators.identity (p := p) (G := fun i => ↥(listGroup (s i))) (V := fun i => ↥(part (a i)))
    (fun i => component (a i)) (fun i => (M i).partCoords (a i))
    recording.child.width recording.child.basis

include v

theorem probeEntries (hr : PermList Γ (fun i => (s i).map (u i))) :
    Word (Γ.bindFin fun i => (regularFrame (M i) (s i) (a i)).gens.length)
      (fun z => Elimination.rows ((M z.1).partCoords (a z.1)).tests
        (((M z.1).partCoords (a z.1)).gens.map
          ((component (a z.1)).act ((regularFrame (M z.1) (s z.1) (a z.1)).gens.get z.2)))) := by
  let l := fun i => (regularFrame (M i) (s i) (a i)).gens
  let k := fun i => (l i).length
  let f := fun i => (u i).comp (listGroup (s i)).subtype
  let r := fun i => componentRestriction (M i) (s i) (hs i) (hn i) (a i)
  have hp := probePerms s a hr
  have ht := Atom.Probe.entries (l := l) (f := fun i => ⇑(f i)) hp recording.child.degree
  exact ((recording.child.liftFin k).evaluate (fun z => ((v z.1).child (r z.1)).faithful)
    (fun z => includeKernel (a z.1) ((l z.1).get z.2)) ht).1

set_option maxHeartbeats 600000 in
theorem probeBasis (hr : PermList Γ (fun i => (s i).map (u i))) :
    Word Γ (fun i => Elimination.rows (regularFrame (M i) (s i) (a i)).coords.tests
      (regularFrame (M i) (s i) (a i)).coords.gens) := by
  let l := fun i => (regularFrame (M i) (s i) (a i)).gens
  let f := fun i => (u i).comp (listGroup (s i)).subtype
  have hk := Atom.Probe.count (l := l) (f := fun i => ⇑(f i)) (probePerms s a hr)
  exact Operators.generators (p := p) (G := fun i => ↥(listGroup (s i)))
    (V := fun i => ↥(part (a i))) (fun i => component (a i)) (fun i => (M i).partCoords (a i))
    recording.child.prime recording.child.width recording.child.basis l hk
    (probeEntries v s hs hn a recording hr) (fun i => (regularFrame (M i) (s i) (a i)).generated)


end GI.RAM.First.Quartic.Inflation.Affine.Data
