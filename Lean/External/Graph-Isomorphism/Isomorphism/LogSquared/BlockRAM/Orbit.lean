module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.LogSquared.BlockRAM.Move
public import GIMachine.First.Quartic.Projection.Cyclic.Spread
public import GIMachine.First.Quartic.LabelScheme.Roster
public import GIMachine.First.Image.Locate

@[expose] public section

/-!
# Orbit order and stabilizer generators in the original cover

Only the orbit tests use the induced action on labels. Schreier
representatives and compression retain the original point action.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3600
set_option maxHeartbeats 850000

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.WideSplit

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.OrdinaryRAM.Regular.Layers
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.First.Affine.Chart

namespace Scene

variable (x : Scene)

abbrev reps := Sift.orbitReps x.orbit x.base x.N.gens
abbrev carrier := cover x.N

theorem find (i j : x.I) :
    ((x.A.candidates x.S i).find? fun g => decide (x.moved i g = j)) =
      some (x.A.align x.S i j) := by
  have h := x.A.align_spec x.S i j
  obtain ⟨u,hu,he⟩ := Sift.orbitReps_complete x.orbit i x.A.roots h.2
  unfold GI.Vector.Homogeneous.Relative.align
  change _ = some (((x.A.candidates x.S i).find? fun g => decide (x.moved i g = j)).getD 1)
  cases e : (x.A.candidates x.S i).find? (fun g => decide (x.moved i g = j)) with
  | none => exact (List.find?_eq_none.mp e u hu (decide_eq_true (he.trans h.1))).elim
  | some g => rfl

end Scene

namespace Input

variable {α β : Type} {Γ : Formula.Context α} {x : α → Scene} (h : Input Γ x)

include h

theorem card : Num Γ (fun a => Fintype.card (x a).I) :=
  h.size.congr (fun _ => (Fintype.card_fin _).symm)

variable (i : ∀ a, (x a).I) (hi : Num Γ (fun a => (i a).val))

include hi

theorem sameBlock :
    Seed.Matches Γ (fun a => (x a).orbit) i (fun a => (x a).carrier) := by
  intro β Δ e r hr g u hg hu
  have z := h.pull (Δ := Δ) e r hr
  have k := hi.pull (Δ := Δ) e r hr
  have p := z.move (fun a => i (e a)) g k hg
  have q := z.move (fun a => i (e a)) u k hu
  apply (First.Quartic.LabelScheme.bit_eq_num p q).congr
  exact fun _ => congrArg bit (propext Fin.val_injective.eq_iff)

theorem transversal (l : ∀ a, List (x a).N.G)
    (hl : PermList Γ (fun a => (l a).map (x a).carrier)) :
    PermList Γ (fun a => (Sift.orbitReps (x a).orbit (i a) (l a)).map (x a).carrier) ∧
    PermList Γ (fun a => (Sift.stabilizerList (x a).orbit (i a) (l a)).map (x a).carrier) :=
  QuarticProjection.Cyclic.transversal (Γ := Γ)
    (n := fun a => (x a).parent.n) (S := fun a => (x a).N.G)
    (Y := fun a => (x a).I) (ρ := fun a => (x a).orbit)
    (x := i) (u := fun a => (x a).carrier) l h.data.degree h.card (h.sameBlock i hi) hl

theorem stabilized (l : ∀ a, List (x a).N.G)
    (hl : PermList Γ (fun a => (l a).map (x a).carrier)) :
    PermList Γ (fun a => ((x a).A.blockRows (x a).S (i a) (l a)).map (x a).carrier) := by
  have hs := (h.transversal i hi l hl).2
  apply Word.congr (hs.compressed h.data.degree)
  intro a
  let N := (x a).N
  exact congrArg (Codec.permutation (x a).parent.n).list.put
    (Window.compress_map (x a).carrier N.numberedDomain.faithful N.domain.member_iff
      groupMember_spec (Sift.stabilizerList (x a).orbit (i a) (l a)))

theorem alignment (j : ∀ a, (x a).I) (hj : Num Γ (fun a => (j a).val)) :
    Scan.Table Γ (fun a => (x a).carrier ((x a).A.align (x a).S (i a) (j a))) := by
  let l := fun a => (x a).A.candidates (x a).S (i a)
  let n := fun a => (l a).length
  let test := fun a g => decide ((x a).moved (i a) g = j a)
  have hl : PermList Γ (fun a => (l a).map (x a).carrier) :=
    (h.transversal i hi (fun a => (x a).A.roots) h.data.roots).1
  have hn := Atom.Probe.count (l := l) (f := fun a => (x a).carrier) hl
  have hg := Atom.Probe.get (Γ := Γ.bindFin n) (l := fun z => l z.1) (f := fun z => (x z.1).carrier)
    (hl.liftFin n) (h.data.degree.liftFin n) (i := Sigma.snd) (Num.finIndex Γ n)
  have ok : Num (Γ.bindFin n) (fun z => bit (test z.1 ((l z.1).get z.2) = true)) := by
    apply ((h.liftFin n).carries (fun z => i z.1) (fun z => j z.1)
      (fun z => (l z.1).get z.2) (hi.liftFin n) (hj.liftFin n) hg).congr
    exact fun _ => congrArg bit (propext (decide_eq_true_iff.symm))
  obtain ⟨k,hk,eq⟩ := Image.find_some (l := l) (q := test) hn ok
    (fun a => (x a).find (i a) (j a))
  exact Word.congr (Atom.Probe.get (l := l) (f := fun a => (x a).carrier)
    hl h.data.degree (i := k) hk) (fun a => congrArg _ (congrArg (x a).carrier (eq a)))

end Input

end GI.Quartic.Large.Linear.Jobs.VectorRAM.WideSplit
end
