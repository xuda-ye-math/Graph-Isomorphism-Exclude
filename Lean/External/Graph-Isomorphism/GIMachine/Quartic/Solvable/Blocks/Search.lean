module

public import GIMachine.Quartic.Solvable.Blocks.Partition

@[expose] public section

/-!
# Class numbers and induced generator permutations

The maximal quotient machine receives the numbered label permutations.
The parent row identifies both the block of every label and the action
on blocks, including when the original label action has a kernel.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Blocks

open Formula Image GI.FiniteAlgebra GI.FiniteAlgebra.Solvable

open GI.Tables First.Maximal

namespace Labels

variable (L : Labels)

def induced := L.number.permCongrHom.toMonoidHom.comp L.τ.toPerm

theorem induced_agrees (g : L.F.N.G) (x : Label L.B) :
    L.induced g (L.number (Quotient.mk _ x)) =
      L.number (Quotient.mk _ (L.ρ.toPerm g x)) := by
  change L.number (L.τ.toPerm g
    (L.number.symm (L.number (Quotient.mk _ x)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

end Labels

namespace Input

variable {α : Type} {Γ : Context α} {L : α → Labels}
variable (h : Input Γ L)

include h

theorem search : Word Γ (fun a => Codec.nat.put (L a).m ++
    (Codec.nat.vector (L a).k).put (L a).parent) := by
  refine Align.service program fee poly_fee ?_ (h.size.put.append h.action)
  intro k a t ht u hl hh
  have g := First.Maximal.run k (RightAction.ofPerm (L a).act) (L a).F.N.gens (L a).numbered
    (L a).search u hl hh
  rw [RightAction.toPerm_ofPerm,(L a).parent_eq.1,(L a).parent_eq.2] at g
  apply g.mono
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  change (Codec.nat.put (L a).k ++ (Codec.nat.put ((L a).F.N.gens.map (L a).act).length ++
    ((L a).F.N.gens.map (L a).act).flatMap (Codec.permutation (L a).k).put)).length ≤ t at ht
  rw [List.length_append,List.length_append,Codec.nat_length,Codec.nat_length,List.length_map] at ht
  unfold Least.size
  omega

theorem classes : Num Γ (fun a => (L a).m) :=
  h.search.headField.congr (fun _ => field_zero _ _)

theorem parent : Atom.Rename.Row Γ (fun a => (L a).parent) := by
  apply (h.search.afterFields (Num.const _ 2)).congr
  intro a
  rw [Restrict.after_succ]
  exact Restrict.after_one _ _

theorem induced : PermList Γ (fun a => (L a).F.N.gens.map (L a).induced) := by
  refine Atom.Rename.lists (B := fun a => (L a).F.N.G) (fun a => (L a).F.N.gens)
    (fun a => (L a).act) (fun a => (L a).induced) h.size h.classes h.action h.parent
    (Atom.Rename.Row.index h.classes) (fun _ => Fin.val_injective) ?_ ?_
  · intro a j
    obtain ⟨q,hq⟩ := (L a).number.surjective j
    obtain ⟨x,rfl⟩ := Quotient.exists_rep q
    refine ⟨(L a).e x, ?_⟩
    rw [Labels.parent,Equiv.symm_apply_apply]
    exact congrArg Fin.val hq
  · intro a g i j he
    obtain ⟨x,rfl⟩ := (L a).e.surjective i
    rw [Labels.parent,Equiv.symm_apply_apply] at he
    have eq : (L a).number (Quotient.mk _ x) = j := Fin.ext he
    rw [Labels.parent,(L a).agrees,Equiv.symm_apply_apply,← eq,(L a).induced_agrees]

end Input

end GI.RAM.First.Quartic.Inflation.Solvable.Blocks
