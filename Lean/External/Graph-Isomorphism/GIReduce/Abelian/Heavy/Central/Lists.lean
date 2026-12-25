module

public import GIReduce.Abelian.Heavy.Central.Prepare

@[expose] public section

/-!
# Computing the center and centralizer of the accepted subgroup

For a successful input the two lists generate full preimages under
any surjective map with the specified kernel. A rejected input yields
empty lists. Both output lengths are bounded by the square of the
permutation degree.
-/

namespace GI.Abelian.Heavy.Compute

open GI.Service Subgroup Function

variable {G K X : Type} [Group G] [Group K] [Finite K] [Fintype X]
  [DecidableEq X] [DecidableEq G] (D : Domain G X) (s : List G)
  (hs : listGroup s = ⊤) (t : List G)

def centerList : List G :=
  match Central.prepare D s hs t with
  | none => []
  | some F => F.inner

def centralizerList : List G :=
  match Central.prepare D s hs t with
  | none => []
  | some F => F.ambient s

theorem centerList_length : (centerList D s hs t).length ≤ Fintype.card X ^ 2 := by
  unfold centerList
  split
  · exact Nat.zero_le _
  · exact Central.Board.inner_length _

theorem centralizerList_length :
    (centralizerList D s hs t).length ≤ Fintype.card X ^ 2 := by
  unfold centralizerList
  split
  · exact Nat.zero_le _
  · exact Central.Board.ambient_length _ _

variable {π : G →* K} {E : Subgroup K} [E.Normal] (onto : Surjective π)
  (kernel : listGroup t = π.ker) (accept : Accept E)

include onto kernel accept

theorem centerList_correct :
    listGroup (centerList D s hs t) = ((center E).map E.subtype).comap π := by
  obtain ⟨F, he, ha, hw⟩ := Central.prepared D s hs t onto kernel accept
  rw [centerList, he]
  exact F.inner_eq.trans (F.center_eq onto ha hw accept)

theorem centralizerList_correct :
    listGroup (centralizerList D s hs t) = (centralizer (E : Set K)).comap π := by
  obtain ⟨F, he, ha, hw⟩ := Central.prepared D s hs t onto kernel accept
  rw [centralizerList, he]
  exact (F.ambient_eq s hs).trans (F.centralizer_eq onto ha hw accept)

end GI.Abelian.Heavy.Compute
