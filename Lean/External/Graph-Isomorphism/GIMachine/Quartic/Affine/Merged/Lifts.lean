module

public import GIMachine.Quartic.Affine.Merged.Interface
public import GIMachine.Quartic.Affine.Nonprincipal.View

@[expose] public section

/-!
# The source numbering of the letter-cover lifts

A restriction uses the same ordered permutation points.  As the supplied
numbering respects this order, the paired sifting data computed in that
numbering are literally the specified lifts.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Merged

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic

open GI.FiniteAlgebra.Transport GI.Position.Batches.Ordinary

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {u : M.G →* Perm m}
    (C : M.LetterCover)

omit [DecidableEq P] in
def letters := C.letters.letterAction.toPerm.comp C.letters.combine

omit [DecidableEq P] in
theorem faithful : Function.Injective (letters C) :=
  C.letters.faithful.comp C.letters.equiv.injective

omit [DecidableEq P] in
theorem letters_apply (g : C.letters.Product) : letters C g = C.letters.perm g := by
  rw [letters, Letters.letterAction, RightAction.toPerm_ofPerm]
  rfl

omit [DecidableEq P] in
def members := asMembers C.H C.gens rfl

omit [DecidableEq P] in
theorem source_list (u : M.G →* Perm m) :
    (members C).map (u.comp C.H.subtype) = C.gens.map u := by
  have he : (members C).map C.H.subtype = C.gens := by
    rw [members,asMembers,List.map_map]
    exact (List.attach_map_val (l := C.gens) (f := id)).trans (List.map_id _)
  exact (List.map_map (l := members C) (f := C.H.subtype) (g := u)).symm.trans
    (congrArg (List.map u) he)

omit [DecidableEq P] in
theorem image_list : (members C).map ((letters C).comp C.project) =
    C.input.generators.map C.letters.perm := by
  change _ = ((members C).map C.project).map C.letters.perm
  rw [List.map_map]
  exact List.map_congr_left (fun x _ => letters_apply C (C.project x))

theorem lifts_eq (view : Descent.View M u) :
    Lifts.compute (u.comp C.H.subtype) (letters C)
      (view.faithful.comp C.H.subtype_injective) (faithful C) C.project (members C) =
      C.lifts := by
  have hm := view.size
  subst m
  have he (x : P) : (M.restrict C.gens).number x = view.e x :=
    Fin.ext (Atom.View.index (Nonprincipal.searchView view) x).symm
  have hu : (M.restrict C.gens).numbered.toPerm = u.comp C.H.subtype := by
    apply MonoidHom.ext
    intro g
    apply Equiv.ext
    intro i
    obtain ⟨x,rfl⟩ := (M.restrict C.gens).number.surjective i
    change (M.restrict C.gens).number
      (M.π.act ((M.restrict C.gens).number.symm ((M.restrict C.gens).number x)) g.val⁻¹) =
      u g.val ((M.restrict C.gens).number x)
    rw [Equiv.symm_apply_apply,he,he]
    exact view.action g.val x
  have eq (g : C.H →* Perm (Fintype.card P)) (hg : Function.Injective g)
      (e : (M.restrict C.gens).numbered.toPerm = g) :
      Lifts.compute g (letters C) hg (faithful C) C.project (members C) = C.lifts := by
    subst g
    rfl
  exact eq _ _ hu

end GI.RAM.First.Quartic.Inflation.Affine.Merged
