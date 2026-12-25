module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Traversal.Program

@[expose] public section

/-!
# Enlarging the presentation and reading the initial packet

The extra generators are identity permutations, with their count
computed from the ordinary packet length. The two columns of the
adjusted packet give the faithful generators and their row images
in exactly the joint order required by the projection.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

variable {α : Type} {Γ : Context α}

theorem padding {s n : α → ℕ} (hs : Num Γ s) (hn : Num Γ n) :
    PermList Γ (fun i => List.replicate (n i) (1 : Perm (s i))) := by
  let l := fun i => List.finRange (n i)
  let f := fun i (_ : Fin (n i)) => (1 : Perm (s i))
  have h := Atom.Probe.mapTables (l := l) f
    (hn.congr (fun _ => List.length_finRange.symm))
    (Scan.Table.identity (hs.liftFin (fun i => (l i).length)))
  apply Word.congr h
  intro i
  apply congrArg (Codec.permutation _).list.put
  simp only [l,f,List.map_const',List.length_finRange]

theorem enlarge {d s : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    (R : ∀ i, Numbered (d i) (s i) (G i)) (t : ∀ i, Tables.Input (G i))
    (hs : Num Γ s) (hm : Num Γ (fun i => (t i).measure (R i)))
    (hg : PermList Γ (fun i => (R i).gens.map (R i).action)) :
    PermList Γ (fun i => (Power.presentation (R i) (t i) 13).gens.map
      (Power.presentation (R i) (t i) 13).action) := by
  apply Word.congr (PermList.append (padding hs (Cap.fixed_power hm 14)) hg)
  intro i
  apply congrArg (Codec.permutation _).list.put
  simp only [Power.presentation,Power.extend,List.map_append,List.map_replicate,map_one]

variable {r : Rates} {a : ℕ} {z : α → Ground r a}

theorem initial (h : Given Γ (fun i => (z i).y)) (ambient : Base Γ (fun i => (z i).x))
    (cols : Scan.Batch Γ (fun i => (z i).base.gens.map ((z i).base.action.prod
      ((z i).y.x.P.subtype.comp (z i).D.project)))) : Ready Γ z := by
  refine ⟨h,⟨ambient.degree,?_,ambient.start⟩,?_⟩
  · apply Word.congr (First.Direct.Extension.left ambient.degree h.data.size cols)
    intro i
    apply congrArg (Codec.permutation _).list.put
    exact List.map_map
  · apply Word.congr (First.Direct.Extension.right ambient.degree h.data.size cols)
    intro i
    apply congrArg (Codec.permutation _).list.put
    dsimp only
    rw [List.map_map,Ground.raw,List.map_map]
    rfl

end GI.Quartic.TableRAM.Primitive.Abelian

