module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Orbit
public import GIMachine.Quartic.Affine.Seed.Local

@[expose] public section

/-!
# Ordered generators of one orbit stabilizer

Stabilize a point of the quotient action with the original leaf group.
Schreier elements are compressed on the faithful domain. Passing to the
stabilizer subtype changes no bytes.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

namespace Source

variable (u : Source)

abbrev stab (a : u.Orbit) := u.w.OrbitStab u.s.gamma a
abbrev embed (a : u.Orbit) := (Jobs.cover u.N).comp (u.stab a).subtype
abbrev gens (a : u.Orbit) := u.w.orbitGens u.s.gamma a

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

theorem moved (j : ∀ i, (u i).Orbit) (hj : Num Γ (fun i => (j i).val))
    (g : ∀ i, (u i).N.G) (hg : Scan.Table Γ (fun i => Jobs.cover (u i).N (g i))) :
    Num Γ (fun i => ((u i).L.action.act (j i) (g i)).val) := by
  apply (((h.outer g hg).inv h.count).apply (j := j) hj).congr
  intro i
  rw [← map_inv,RightAction.toPerm_apply,inv_inv]

theorem matchesAt (j : ∀ i, (u i).Orbit) (hj : Num Γ (fun i => (j i).val)) :
    GI.RAM.First.Affine.Chart.Seed.Matches Γ (fun i => (u i).L.action) j
      (fun i => Jobs.cover (u i).N) := by
  intro β Δ e r hr g f hg hf
  let h' := h.pull e r hr
  let j' := fun a => j (e a)
  have hj' := hj.pull e r hr
  exact (bit_eq_num (h'.moved j' hj' g hg) (h'.moved j' hj' f hf)).congr
    fun _ => congrArg bit (propext Fin.val_inj)

theorem schreier (j : ∀ i, (u i).Orbit) (hj : Num Γ (fun i => (j i).val)) :
    PermList Γ (fun i => ((u i).w.orbitSchreier (u i).s.gamma (j i)).map
      (Jobs.cover (u i).N)) := by
  have size : Num Γ (fun i => Fintype.card (u i).Orbit) :=
    h.count.congr (fun _ => (Fintype.card_fin _).symm)
  have s := (GI.RAM.QuarticProjection.Cyclic.transversal (ρ := fun i => (u i).L.action)
    (x := j) (u := fun i => Jobs.cover (u i).N) (fun i => (u i).N.gens)
    h.seed.degree size (h.matchesAt j hj) h.seed.perms).2
  apply Word.congr (s.compressed h.seed.degree)
  intro i
  exact congrArg (Codec.permutation _).list.put
    (Atom.Grow.reduce_map (u i).N.domain (Jobs.cover (u i).N) (u i).s.view.faithful _).symm

theorem generators (j : ∀ i, (u i).Orbit) (hj : Num Γ (fun i => (j i).val)) :
    PermList Γ (fun i => ((u i).gens (j i)).map ((u i).embed (j i))) := by
  apply Word.congr (h.schreier j hj)
  intro i
  dsimp only
  apply congrArg (Codec.permutation _).list.put
  rw [Source.gens,GI.Vector.Affine.Job.Seed.orbitGens,asMembers,List.map_map]
  exact (List.attach_map_val (l := (u i).w.orbitSchreier (u i).s.gamma (j i))
    (f := Jobs.cover (u i).N)).symm

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
