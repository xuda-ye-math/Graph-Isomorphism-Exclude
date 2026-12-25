module

public import GIReduce.Bound.Ordinary.Enlarge.Side

@[expose] public section

/-!
# The independent expansions over one common top

Pair each generator of the first expansion with a lift in the
second. The independent kernel of the second expansion supplies
all remaining freedom. Both permutation actions are retained for
sifting and lifting correlated answers.
-/

namespace GI.Faithful.Linked.Presented.Side

open GI.Service

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} {x : Presented d m s k n G Q}
    (A : x.Side)

abbrev E := A.presented.grouped
abbrev Hull := A.E.P.hull
abbrev read := A.E.P.read
abbrev point := A.E.P.value

def pick (q : Q) : A.Hull := A.E.P.lift (A.presented.input.pick q)

theorem pick_top (q : Q) : A.read (A.pick q) = q := A.presented.input.pick_top q

variable (B : x.Side)

abbrev Pairs := equalPairs A.read B.read

def left : A.Pairs B →* A.Hull := (MonoidHom.fst _ _).comp (A.Pairs B).subtype

def right : A.Pairs B →* B.Hull := (MonoidHom.snd _ _).comp (A.Pairs B).subtype

def top : A.Pairs B →* Q := A.read.comp (A.left B)

theorem common (g : A.Pairs B) : A.top B g = B.read (A.right B g) := g.property

theorem onto_top : Function.Surjective (A.top B) := fun q =>
  ⟨⟨(A.pick q,B.pick q),(A.pick_top q).trans (B.pick_top q).symm⟩,A.pick_top q⟩

def matched := A.E.complete.map fun g => (g,B.pick (A.read g))

def joined := A.matched B ++ productGenerators [] B.E.pieces

theorem joined_eq : listGroup (A.joined B) = A.Pairs B := by
  rw [joined,listGroup_append,listGroup_product,B.E.pieces_eq,
    show listGroup ([] : List A.Hull) = ⊥ by simp [listGroup]]
  apply equalPairs_generated _ _ _ _ bot_le
  · intro p hp
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hp
    exact (B.pick_top _).symm
  rw [matched,List.map_map]
  change listGroup (A.E.complete.map id) = ⊤
  rw [List.map_id,A.E.complete_eq]

def pairAction : A.Pairs B →* Perm ((s+n)+(s+n)) :=
  finSumFinEquiv.permCongrHom.toMonoidHom.comp
    ((Equiv.Perm.sumCongrHom _ _).comp
      ((A.E.permutation.prodMap B.E.permutation).comp (A.Pairs B).subtype))

theorem pair_injective : Function.Injective (A.pairAction B) :=
  finSumFinEquiv.permCongrHom.injective.comp (Equiv.Perm.sumCongrHom_injective.comp
    ((A.E.permutation_injective.prodMap B.E.permutation_injective).comp
      (A.Pairs B).subtype_injective))

def pairNumbered : Numbered d ((s+n)+(s+n)) (A.Pairs B) where
  action := A.pairAction B
  injective := A.pair_injective B
  gens := fullList _ _ (A.joined_eq B)
  generated := fullList_eq _ _ _
  classBound := (Wreath.product_class A.E.enlargement.classBound
    B.E.enlargement.classBound).subgroup _

theorem pair_length : (A.pairNumbered B).gens.length = A.E.complete.length + B.E.pieces.length := by
  simp only [pairNumbered,fullList,liftList_length,joined,matched,productGenerators,
    List.length_append,List.length_map,List.length_nil,Nat.zero_add]

end GI.Faithful.Linked.Presented.Side
