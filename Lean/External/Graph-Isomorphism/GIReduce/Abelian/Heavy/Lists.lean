module

public import GIReduce.Abelian.Heavy.Run

@[expose] public section

/-!
# Generator-list interface for the invariant alternative

Supply generators of the permutation cover and of the denominator.
The denominator is normalized and compressed by the same cover
operations as the intermediate commutator nodes. The numerical
comparison is the integer mass test, including the center.
-/

namespace GI.Abelian.Heavy.Compute

open GI.Height GI.Service GI.Vector.Affine.Search Subgroup Function

variable {G K X : Type} [Group G] [Group K] [Finite K] [Fintype X]
    [DecidableEq X] [DecidableEq G] (D : Domain G X)
    (s : List G) (hs : listGroup s = ⊤) (t : List G)

def base : Node G (Fintype.card X) where
  group := normalClosure {x | x ∈ t}
  normal := inferInstance
  gens := D.normal s t
  generated := D.normal_eq hs t
  short := D.normal_bound _ _

def lists : Option (List G) :=
  (run D s hs (base D s hs t)).map Node.gens

theorem length {l : List G} (he : lists D s hs t = some l) :
    l.length ≤ Fintype.card X ^ 2 := by
  obtain ⟨W,_,rfl⟩ := Option.map_eq_some_iff.mp he
  exact W.short

variable {π : G →* K} (onto : Surjective π) (kernel : listGroup t = π.ker)

include kernel in
omit [Finite K] in
theorem base_eq : π.ker = (base D s hs t).group := by
  apply le_antisymm
  · rw [← kernel,listGroup,closure_le]
    exact subset_normalClosure
  · exact normalClosure_le_normal (fun _ hx => kernel.le (subset_closure hx))

include onto kernel

theorem lists_correct (E : Subgroup K) [E.Normal] :
    Accept E ↔ ∃ l, lists D s hs t = some l ∧ listGroup l = E.comap π := by
  rw [correct D s hs _ onto (base_eq D s hs t kernel)]
  constructor
  · rintro ⟨W,hw,he⟩
    exact ⟨W.gens,by rw [lists,hw]; rfl,W.generated.trans he⟩
  · rintro ⟨l,hl,he⟩
    obtain ⟨W,hw,rfl⟩ := Option.map_eq_some_iff.mp hl
    exact ⟨W,hw,W.generated.symm.trans he⟩

theorem lists_none : lists D s hs t = none ↔
    ∀ E : Subgroup K, ∀ _ : E.Normal, ¬ Accept E := by
  rw [lists,Option.map_eq_none_iff,none_iff D s hs _ onto (base_eq D s hs t kernel)]

theorem lists_some {l : List G} (hl : lists D s hs t = some l) :
    ∃ E : Subgroup K, ∃ _ : E.Characteristic, Accept E ∧
      listGroup l = E.comap π ∧ (listGroup l).map π = E := by
  obtain ⟨W,hw,rfl⟩ := Option.map_eq_some_iff.mp hl
  have hn := W.normal.map π onto
  have h := base_eq D s hs t kernel
  obtain ⟨ha,accept⟩ := sound D s hs _ onto h hw
  exact ⟨_,accept.characteristic,accept,W.generated.trans
    (comap_map_eq_self (h.le.trans ha)).symm,congrArg (Subgroup.map π) W.generated⟩

theorem lists_alternative {d b : ℕ} (bounds : Bounds K d b) (hd : 0 < d) :
    (lists D s hs t = none ∧ mass K ≤ 3 * (Nat.log 2 d + b)) ∨
    ∃ l : List G, lists D s hs t = some l ∧ l.length ≤ Fintype.card X ^ 2 ∧
      ∃ E : Subgroup K, ∃ _ : E.Characteristic, Accept E ∧
        listGroup l = E.comap π ∧ mass (K ⧸ E) + mass (center E) ≤ Nat.log 2 d + b := by
  cases he : lists D s hs t with
  | none => exact Or.inl ⟨rfl,bounds.rejected hd ((lists_none D s hs t onto kernel).mp he)⟩
  | some l =>
    obtain ⟨E,_,accept,hg,_⟩ := lists_some D s hs t onto kernel he
    exact Or.inr ⟨l,rfl,length D s hs t he,E,inferInstance,accept,hg,bounds.accepted hd accept⟩

end GI.Abelian.Heavy.Compute
