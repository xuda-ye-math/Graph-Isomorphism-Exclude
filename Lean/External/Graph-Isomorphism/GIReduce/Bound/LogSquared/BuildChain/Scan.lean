module

public import GIReduce.Vector.Affine.Search.Section
public import GIReduce.Table.Fixed.Chain
public import GITheory.Group.Abelian.Extension

@[expose] public section

/-!
# Shrinking an interval by a single pass over quotient representatives
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide.BuildChain

open GI.Service GI.Tables.Fixed GI.ChiefStep GI.Vector.Affine.Search
variable {G X : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq G]
    (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)
    (B U : Node G (Fintype.card X))

abbrev membership : DecidablePred (· ∈ B.group) :=
  fun a => decidable_of_iff _ ((D.member_iff B.gens a).trans (by rw [B.generated]))

def scan : List G → Node G (Fintype.card X) → Node G (Fintype.card X)
  | [], V => V
  | a :: l, V =>
    letI := membership D B
    letI := membership D V
    if a ∈ V.group ∧ a ∉ B.group then scan l (B.grow D s hs a) else scan l V

theorem scan_spec (l : List G) (V : Node G (Fintype.card X)) (hv : B.group < V.group) :
    let Z := scan D s hs B l V
    B.group < Z.group ∧ Z.group ≤ V.group ∧
      ∀ a ∈ l, a ∈ Z.group → a ∉ B.group → Z.group ≤ (B.grow D s hs a).group := by
  induction l generalizing V with
  | nil => exact ⟨hv,le_rfl,fun _ ha => False.elim (List.not_mem_nil ha)⟩
  | cons a l ih =>
    dsimp only [scan]
    split
    · rename_i ha
      have ht := ih (B.grow D s hs a)
        (lt_of_le_not_ge le_sup_left (fun h => ha.2 (h (B.grow_mem D s hs a))))
      refine ⟨ht.1,ht.2.1.trans (B.grow_le D s hs a hv.le ha.1),?_⟩
      rw [List.forall_mem_cons]
      exact ⟨fun _ _ => ht.2.1,ht.2.2⟩
    rename_i ha
    have ht := ih V hv
    refine ⟨ht.1,ht.2.1,?_⟩
    rw [List.forall_mem_cons]
    exact ⟨fun h hb => False.elim (ha ⟨ht.2.1 h,hb⟩),ht.2.2⟩

end GI.LogSquared.Wide.BuildChain
