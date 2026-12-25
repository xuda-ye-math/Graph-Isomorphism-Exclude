module

public import GIMachine.First.Atom.Rename.Labels

@[expose] public section

/-!
# Inducing visible actions on invariant partitions

The class number row allows repeats and follows the original point order.
The block numbering follows the deduplicated order of the actual partition.
The kernel computation can use the resulting tables even if the action
on classes is not faithful.
-/

noncomputable section

namespace GI.RAM.First.Atom.Rename

open Formula GI.Service
open GI.Faithful (Perm)

section
variable {v : View} (P : Partition v.D)

def blockNumber : Quotient P.r ≃ Fin (Fintype.card (Quotient P.r)) :=
  View.number P.points (List.nodup_dedup _) P.covers

def blockAction : v.G →* Perm (Fintype.card (Quotient P.r)) :=
  (blockNumber P).permCongrHom.toMonoidHom.comp P.action.toPerm

theorem block_agrees (g : v.G) (x : v.X) :
    blockAction P g (blockNumber P (Quotient.mk _ x)) =
      blockNumber P (Quotient.mk _ (v.D.ρ.toPerm g x)) := by
  change blockNumber P (P.action.toPerm g
    ((blockNumber P).symm (blockNumber P (Quotient.mk _ x)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

end

variable {α : Type} {Γ : Context α}

theorem blocks (v : α → View) (s : ∀ a, List (v a).G) (P : ∀ a, Partition (v a).D)
    (hn : Num Γ (fun a => (v a).n))
    (hs : Image.PermList Γ (fun a => (s a).map (v a).act))
    (hm : Num Γ (fun a => Fintype.card (Quotient (P a).r)))
    (hp : Word Γ (fun a => fields ((v a).D.points.map fun y =>
      (P a).points.idxOf (Quotient.mk _ y)))) :
    Image.PermList Γ (fun a => (s a).map (blockAction (P a))) := by
  let c := fun a (x : (v a).X) => (blockNumber (P a) (Quotient.mk _ x)).val
  have parent := Row.ofPoints v c hp
  refine lists (B := fun a => (v a).G) s (fun a => (v a).act)
    (fun a => blockAction (P a)) hn hm hs parent (Row.index hm)
    (fun _ => Fin.val_injective) ?_ ?_
  · intro a j
    obtain ⟨q, hq⟩ := (blockNumber (P a)).surjective j
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    refine ⟨(v a).e x, ?_⟩
    rw [Equiv.symm_apply_apply]
    exact congrArg Fin.val hq
  · intro a g i j he
    obtain ⟨x, rfl⟩ := (v a).e.surjective i
    rw [Equiv.symm_apply_apply] at he
    have eq : blockNumber (P a) (Quotient.mk _ x) = j := Fin.ext he
    rw [(v a).agrees, Equiv.symm_apply_apply, ← eq, block_agrees]

theorem quotient (v : α → View) (s : ∀ a, List (v a).G) (P : ∀ a, Partition (v a).D)
    (hf : ∀ a, Function.Injective (P a).action.toPerm)
    (hn : Num Γ (fun a => (v a).n))
    (hs : Image.PermList Γ (fun a => (s a).map (v a).act))
    (hm : Num Γ (fun a => Fintype.card (Quotient (P a).r)))
    (hp : Word Γ (fun a => fields ((v a).D.points.map fun y =>
      (P a).points.idxOf (Quotient.mk _ y)))) :
    Image.PermList Γ (fun a => (s a).map (View.ofDomain ((P a).domain (hf a))).act) :=
  blocks v s P hn hs hm hp

end GI.RAM.First.Atom.Rename
