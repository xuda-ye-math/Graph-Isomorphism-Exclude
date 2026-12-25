module

public import Isomorphism.First.Alternative.Short.Number.Shape

@[expose] public section

/-!
# Wreath letters in the paired source action

Each single-coordinate letter is written in both projections at the
same index. The two outer permutations also agree on every swap.
-/

namespace GI.RAM.ShortRead

open Formula First GI.Faithful

variable {α : Type} {Γ : Context α} {d : α → ℕ}
    {r : ∀ a, Short (d a)} {i j : ∀ a, Fin (r a).q}
    {x : ∀ a, (r a).J.cover.group} {y : ∀ a, (r a).B.group}

namespace Shape

theorem single (h : Shape Γ r) (hi : Num Γ (fun a => (i a).val))
    (hx : Scan.Table Γ (fun a => (x a).val)) (hy : Scan.Table Γ (fun a => (y a).val)) :
    Scan.Table Γ (fun a => (r a).onSource
      (Wreath.singleMap _ _ (i a) (x a,y a))) := by
  let q := fun a => (r a).q
  let H := Num.finIndex Γ q
  have g := hi.liftFin q
  have t := Word.iteEq H g (hx.liftFin q) ((Scan.Table.identity h.top).liftFin q)
  have u := Word.iteEq H g (hy.liftFin q) ((Scan.Table.identity h.small).liftFin q)
  apply h.pair (z := fun a => Wreath.singleMap _ _ (i a) (x a,y a))
  · refine ⟨Scan.Table.identity h.blocks,t.congr ?_⟩
    intro z
    change _ = (Codec.permutation _).put
      (Pi.mulSingle (M := fun _ => (r z.1).J.cover.group × (r z.1).B.group)
        (i z.1) (x z.1,y z.1) z.2).1.val
    by_cases e : z.2 = i z.1
    · rw [ite_eq_left (congrArg Fin.val e),e,Pi.mulSingle_eq_same]
    · rw [ite_eq_right (mt Fin.ext e),Pi.mulSingle_eq_of_ne e]
      rfl
  · refine ⟨Scan.Table.identity h.blocks,u.congr ?_⟩
    intro z
    change _ = (Codec.permutation _).put
      (Pi.mulSingle (M := fun _ => (r z.1).J.cover.group × (r z.1).B.group)
        (i z.1) (x z.1,y z.1) z.2).2.val
    by_cases e : z.2 = i z.1
    · rw [ite_eq_left (congrArg Fin.val e),e,Pi.mulSingle_eq_same]
    · rw [ite_eq_right (mt Fin.ext e),Pi.mulSingle_eq_of_ne e]
      rfl

theorem swap (h : Shape Γ r) (hi : Num Γ (fun a => (i a).val))
    (hj : Num Γ (fun a => (j a).val)) :
    Scan.Table Γ (fun a => (r a).onSource (Wreath.blockMap _ _ (Equiv.swap (i a) (j a)))) := by
  let q := fun a => (r a).q
  have out : Scan.Table Γ (fun a => Equiv.swap (i a) (j a)) :=
    Scan.table h.blocks ((Blocks.swap_num (hi.liftFin q) (hj.liftFin q) (Num.finIndex Γ q)).congr
      fun z => Blocks.swap_eq _ _ z.2)
  apply h.pair (z := fun a => Wreath.blockMap _ _ (Equiv.swap (i a) (j a)))
  · exact ⟨out,(Scan.Table.identity h.top).liftFin q⟩
  · exact ⟨out,(Scan.Table.identity h.small).liftFin q⟩

end Shape
end GI.RAM.ShortRead
