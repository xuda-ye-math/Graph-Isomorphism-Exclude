module

public import GIMachine.First.Meet.Numbering

@[expose] public section

/-!
# Exact generator and representative layout

The wreath construction always adds the single block swap, even when
it is the identity. Keeping it at the end of the ambient list makes
the entire request agree literally with the specified dialogue.
-/

namespace GI.RAM.First.Meet

open GI.Faithful GI.Tables

variable {G : Type} [Group G] {d p n : ℕ}

structure Linked (a : GeneratorCoset (Perm p)) (b : GeneratorCoset (Perm n)) : Prop where
  rows : List.Forall₂ Extends a.generators b.generators
  representative : Extends a.rep b.rep

theorem linked_map {X : Type} [Group X] (u : X →* Perm p) (v : X →* Perm n)
    (h : ∀ x, Extends (u x) (v x)) (z : GeneratorCoset X) :
    Linked (z.project u) (z.project v) := by
  refine ⟨?_,h z.rep⟩
  change List.Forall₂ Extends (z.generators.map u) (z.generators.map v)
  rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  exact List.forall₂_iff_get.mpr ⟨rfl,fun _ _ _ => h _⟩

def insert (d : ℕ) (G : Type) [Group G] : G →* Source d G :=
  (Wreath.map (Fin 1) (MonoidHom.inl _ _)).comp (Pair.embed G)

abbrev expand (R : Numbered d p G) := (padded R).comp (insert d G)
abbrev reduce (R : Numbered d p G) := R.action.comp (project d G)

theorem extends_expand (R : Numbered d p G) (g : G) :
    Extends (R.action g) (expand R g) :=
  extends_padded R (insert d G g)

theorem linked_expand (R : Numbered d p G) (a : GeneratorCoset G) :
    Linked (a.project R.action) (a.project (expand R)) :=
  linked_map _ _ (extends_expand R) a

theorem linked_reduce (R : Numbered d p G) (a : GeneratorCoset (Source d G)) :
    Linked (a.project (reduce R)) (a.project (padded R)) :=
  linked_map _ _ (extends_padded R) a

theorem single (d : ℕ) (g : G) :
    Wreath.singleMap _ (Fin 1) 0 (MonoidHom.inl G (noExtra d).group g) = insert d G g := by
  refine Wreath.ext ?_ rfl
  funext i
  rw [Subsingleton.elim i 0]
  exact Pi.mulSingle_eq_same (M := fun _ : Fin 1 => G × (noExtra d).group) 0
    (MonoidHom.inl G (noExtra d).group g)

theorem ambient (R : Numbered d p G) :
    Wreath.generators 1 (addAuxiliary R (noExtra d)).gens =
      R.gens.map (insert d G) ++ [1] := by
  change Wreath.generators 1 (productGenerators R.gens ([] : List (noExtra d).group)) = _
  rw [Wreath.generators, productGenerators, List.map_nil, List.append_nil,
    show List.finRange 1 = [0] by decide,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.map_cons,List.map_nil,List.map_map]
  have e : Wreath.singleMap _ (Fin 1) 0 ∘ MonoidHom.inl G (noExtra d).group = insert d G :=
    funext (single d)
  rw [e,Equiv.swap_self]
  rfl

theorem ambient_numbered (R : Numbered d p G) :
    (Wreath.generators 1 (addAuxiliary R (noExtra d)).gens).map (padded R) =
      R.gens.map (expand R) ++ [1] := by
  rw [ambient,List.map_append,List.map_cons,List.map_nil,map_one,List.map_map]
  rfl

theorem project_twice {H K : Type} [Group H] [Group K]
    (u : G →* H) (v : H →* K) (a : GeneratorCoset G) :
    (a.project u).project v = a.project (v.comp u) := by
  rw [GeneratorCoset.project,GeneratorCoset.project,List.map_map]
  rfl

end GI.RAM.First.Meet
