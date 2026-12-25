module

public import Isomorphism.LogSquared.ExplicitRAM.Read
public import GIMachine.Window.Canonical
public import GIMachine.First.Image.Conditional

@[expose] public section

/-!
# Restoring the denominator in a cell using visible permutations

The program appends the denominator list before compressing. A
missing cell remains missing, including when the action has a kernel.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Explicit.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Quartic.Large.Linear.Jobs.Transport

variable {α β : Type} {Γ : Context α} {v n : α → ℕ} {c : ∀ i, Cover (Fin (v i))}

theorem dropBit {w : α → Bits} {b : α → Bool}
    (h : Word Γ (fun i => b i :: w i)) : Word Γ w :=
  (h.drop (Num.const _ 1)).congr (fun _ => rfl)

theorem headBit {w : α → Bits} (h : Word Γ w) :
    Num Γ (fun i => bit ((w i).headD false = true)) := by
  apply Word.congr (h.iteTop (Num.const Γ 1) (Num.const Γ 0))
  intro i
  change (if (w i).headD false then ones 1 else ones 0) = ones (bit ((w i).headD false = true))
  split <;> rename_i he
  · rw [bit_true he]
  · rw [bit_false he]

theorem Given.someCell (h : Given Γ c) {z : ∀ i, GeneratorCoset (c i).group}
    (hw : Word Γ (fun i => output (c i) (some (z i)))) :
    Word Γ (fun i => output (c i) (close (c i) (some (z i)))) := by
  let g := fun i => (z i).generators.map (c i).group.subtype
  let r := fun i => (Codec.permutation (v i)).put ((c i).group.subtype (z i).rep)
  have a := dropBit (b := fun _ => true)
    (w := fun i => (Codec.permutation (v i)).list.put (g i) ++ r i) hw
  obtain ⟨hg,hr⟩ := readList a
  have m := (hg.append h.relations).compressed h.degree
  apply ((Word.bit Γ true).append (Word.append m hr)).congr
  intro i
  have eq : compressGenerators (g i ++ (c i).relations.map (c i).group.subtype) =
      (compressGenerators ((z i).generators ++ (c i).relations)).map (c i).group.subtype := by
    unfold g
    rw [← List.map_append]
    exact Window.compress_map _ (c i).group.subtype_injective groupMember_spec groupMember_spec _
  dsimp only
  rw [eq]
  rfl

theorem Given.closeCell (h : Given Γ c) {z : ∀ i, Reply (c i)}
    (hw : Word Γ (fun i => output (c i) (z i))) :
    Word Γ (fun i => output (c i) (close (c i) (z i))) := by
  let P := fun i => ∃ x, z i = some x
  have ht : Num Γ (fun i => bit (P i)) := by
    apply (headBit hw).congr
    intro i
    apply congrArg bit
    apply propext
    unfold P
    cases z i <;> simp [output,ambient,Codec.option]
  refine cases_word ht ?_ ?_
  · let f := @Subtype.val α P
    choose a ha using fun i : Subtype P => i.property
    have u := (h.pull f).someCell (z := a)
      ((hw.reindex f).congr fun i => congrArg (output (c i.val)) (ha i))
    exact u.congr fun i => congrArg (fun x => output (c i.val) (close (c i.val) x)) (ha i).symm
  · apply (Word.bit _ false).congr
    intro i
    cases e : z i.val with
    | none => rfl
    | some x => exact (i.property ⟨x,e⟩).elim

end GI.LogSquared.Explicit.Wire
end
