module

public import GIMachine.Quartic.Affine.Seed.Coordinates
public import GIMachine.First.Quartic.Projection.Cyclic.Spread
public import GIMachine.First.Atom.Grow.Closure

@[expose] public section

/-!
# The ordered generators of the label stabilizer

The visible permutation cover continues to represent the stabilizer.
Reducing the Schreier list uses its original point order. The same
list can also be read in any local chart with a visible loop map.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed.Input

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra.Transport

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}
    (h : Input Γ u x w)

include h

theorem labelGens :
    PermList Γ (fun a => ((w a).labelGens ((w a).label 1)).map (u a)) := by
  have size : Num Γ (fun a => Fintype.card (w a).Index) := by
    apply h.rows.congr
    intro a
    exact (Fintype.card_congr (w a).index).trans (Fintype.card_fin _) |>.symm
  have this := (QuarticProjection.Cyclic.transversal (ρ := fun a => (w a).labels)
    (x := fun a => (w a).label 1) (u := u) (fun a => (M a).gens)
    h.degree size h.factorMatches h.perms).2
  apply Word.congr (this.compressed h.degree)
  intro a
  exact congrArg (Codec.permutation _).list.put
    (Atom.Grow.reduce_map (M a).domain (u a) (h.view a).some.faithful _).symm

theorem localGens :
    PermList Γ (fun a => ((w a).localGens ((w a).label 1)).map
      ((u a).comp ((w a).labels.stabilizer ((w a).label 1)).subtype)) := by
  apply Word.congr h.labelGens
  intro a
  dsimp only
  apply congrArg (Codec.permutation _).list.put
  rw [Job.Seed.localGens,asMembers,List.map_map]
  exact (List.attach_map_val (l := (w a).labelGens ((w a).label 1)) (f := u a)).symm

theorem localImages {n : α → ℕ}
    {f : ∀ a, (w a).labels.stabilizer ((w a).label 1) →* Perm (n a)}
    (l : Loops Γ u x w f) :
    PermList Γ (fun a => ((w a).localGens ((w a).label 1)).map (f a)) := by
  let s := fun a => (w a).localGens ((w a).label 1)
  let t := fun a => (u a).comp ((w a).labels.stabilizer ((w a).label 1)).subtype
  let k := fun a => (s a).length
  have count := Atom.Probe.count (l := s) (f := fun a => t a) h.localGens
  have rows := Atom.Probe.entries (l := s) (f := fun a => t a) h.localGens h.degree
  exact Atom.Probe.mapTables (l := s) (fun a => f a) count
    (l (Γ.bindFin k) Sigma.fst some (fun _ _ => rfl) (fun z => (s z.1).get z.2) rows)

end GI.RAM.First.Quartic.Inflation.Affine.Seed.Input
