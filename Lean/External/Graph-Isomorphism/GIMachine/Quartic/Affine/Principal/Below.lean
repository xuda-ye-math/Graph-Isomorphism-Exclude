module

public import GIMachine.First.Atom.General.Result
public import GIReduce.Vector.Affine.Principal.Below

@[expose] public section

/-!
# Selecting an atom below the prescribed upper endpoint

The search runs in the restricted permutation cover. Both input lists
are already numbered by the ambient action. Restriction preserves the
ordered point set, so the exact representative returned by the search
has a permutation table in the same numbering.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine

open Search GI.Service GI.ChiefStep GI.FiniteAlgebra.Transport Subgroup

abbrev Endpoint (v : Atom.View) := Node v.G (Fintype.card v.X)

variable (v : Atom.View) (B K : Endpoint v)


def lowerGens (h : B.group ≤ K.group) :=
  (asMembers B.group B.gens B.generated).map (inclusion h)

theorem lowerGens_eq (h : B.group ≤ K.group) :
    listGroup (lowerGens v B K h) =
      ((QuotientGroup.mk' B.group).subgroupMap K.group).ker := by
  rw [lowerGens,listGroup_map,asMembers_generated,Subgroup.map_top,inclusion_range,
    Subgroup.ker_subgroupMap,QuotientGroup.ker_mk']

theorem lowerGens_map (h : B.group ≤ K.group) :
    (lowerGens v B K h).map (v.restrict K.group).act = B.gens.map v.act := by
  change (lowerGens v B K h).map (fun a => v.act a.val) = _
  rw [lowerGens,asMembers,List.map_map,List.map_map]
  exact List.attach_map_val (l := B.gens) (f := v.act)

theorem upperGens_map :
    (fullList K.group K.gens K.generated).map (v.restrict K.group).act =
      K.gens.map v.act := by
  rw [Atom.View.restrict_act]
  exact (List.map_map (l := fullList K.group K.gens K.generated)
    (g := v.act) (f := K.group.subtype)).symm.trans
      (congrArg (List.map v.act) (liftList_map _ _ _))

variable {α : Type} {Γ : Context α} (w : α → Atom.View)
    (L U : ∀ a, Endpoint (w a))

theorem belowAtom (h : ∀ a, (L a).group < (U a).group)
    (hn : Num Γ (fun a => (w a).n))
    (hl : PermList Γ (fun a => (L a).gens.map (w a).act))
    (hu : PermList Γ (fun a => (U a).gens.map (w a).act)) :
    Scan.Table Γ (fun a => (w a).act
      ((L a).belowAtom (w a).D (U a) (h a)).val.val) := by
  let V := fun a => (w a).restrict (U a).group
  let s := fun a => fullList (U a).group (U a).gens (U a).generated
  let t := fun a => lowerGens (w a) (L a) (U a) (h a).le
  let T := fun a => sectionGroup (L a).group (U a).group
  let : ∀ a, Nontrivial (T a) := fun a => (L a).section_nontrivial (U a) (h a)
  let φ := fun a => (QuotientGroup.mk' (L a).group).subgroupMap (U a).group
  have hg : PermList Γ (fun a => (s a).map (V a).act) := by
    apply Word.congr hu
    intro a
    exact congrArg (Codec.permutation (w a).n).list.put (upperGens_map (w a) (U a)).symm
  have ht : PermList Γ (fun a => (t a).map (V a).act) := by
    apply Word.congr hl
    intro a
    exact congrArg (Codec.permutation (w a).n).list.put
      (lowerGens_map (w a) (L a) (U a) (h a).le).symm
  exact Atom.General.atom Atom.General.select V s (fun _ => fullList_eq _ _ _)
    (T := fun a => ↥(T a)) φ (fun _ => MonoidHom.subgroupMap_surjective _ _) t
    (fun a => lowerGens_eq (w a) (L a) (U a) (h a).le) hn hg ht

end GI.RAM.First.Quartic.Inflation.Affine.Principal
