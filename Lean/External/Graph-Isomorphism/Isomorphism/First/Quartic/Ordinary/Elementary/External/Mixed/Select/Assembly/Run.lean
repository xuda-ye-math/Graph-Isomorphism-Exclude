module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Assembly.Adjust

@[expose] public section

/-!
# Exact assembly of the next subgroup from the supplied flag

Append the adjusted generators to the common fixer, in that order,
then run the single membership-based compression of the semantic step.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

namespace Pass

variable (x : Pass) (D : x.Supply)

def raw : List x.H :=
  let _ := x.decΩ D
  let _ := x.finΩ D
  D.toFlag.update x.ρ x.a.R.points x.js (x.roster D) (internal x.s)

theorem update_gens :
    (x.update D).gens = compressWith (Sift.fastMember x.ρ x.a.R.points) (x.raw D) := by
  let _ := x.decΩ D
  let _ := x.finΩ D
  change compressWith (Sift.fastMember x.ρ x.a.R.points) (D.toFlag.update
    x.ρ x.a.R.points ((internal x.js).map x.J.subtype) (x.roster D) (internal x.s)) = _
  rw [internal_map]
  rfl

end Pass

variable {α β : Type} {Γ : Formula.Context α} {x : α → Pass}
    {D : ∀ i, (x i).Supply}

namespace Supplied

variable (h : Supplied Γ x D)
include h

theorem adjusted :
    PermList Γ (fun i => ((internal (x i).s).map fun g =>
      (x i).adjust (D i) g ((x i).roster (D i))).map (x i).u) := by
  let s := fun i => internal (x i).s
  let k := fun i => (s i).length
  have ht := Atom.Probe.entries (l := s) (f := fun i => (x i).u)
    h.known.internal_gens h.known.scene.degree
  have hr := (h.liftFin k).adjust (fun z => (s z.1).get z.2) ht
  apply Word.congr (Atom.Probe.mapTables (l := s) (fun i g =>
    (x i).u ((x i).adjust (D i) g ((x i).roster (D i))))
    (Atom.Probe.count (l := s) (f := fun i => (x i).u) h.known.internal_gens) hr)
  intro i
  simp only [s,List.map_map]
  rfl

theorem raw : PermList Γ (fun i => ((x i).raw (D i)).map (x i).u) := by
  apply Word.congr ((h.fixer (fun i => (x i).roster (D i)) h.roster).append h.adjusted)
  intro i
  simp only [Pass.raw,Selection.Flag.update,List.map_append]

end Supplied

theorem assemble : Assembles := by
  intro α Γ x D h
  apply Word.congr (compact (fun i => (x i).ρ) (fun i => (x i).a.R.points)
    (fun i => (x i).u) (fun i => (x i).faithful) (fun i => (x i).a.R.complete)
    (fun i => (x i).injective) h.known.scene.degree (fun i => (x i).raw (D i)) h.raw)
  intro i
  exact congrArg (Codec.permutation _).list.put
    (congrArg (List.map (x i).u) ((x i).update_gens (D i))).symm

theorem advances_of_search (h : Searches) : Advances := advances_of_parts h assemble

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

