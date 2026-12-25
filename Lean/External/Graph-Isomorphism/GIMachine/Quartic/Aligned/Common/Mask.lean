module

public import GIMachine.Quartic.Aligned.Common.View

@[expose] public section

/-!
# Restricting a permutation to a selected row

The mask uses zero-based natural row numbers and the original point
order. For paired actions a second version preserves the top block.
Only the permutations and the owner vector are machine data.
-/

namespace GI.RAM.Quartic.Aligned.Common

open Formula First GI.Faithful

variable {α : Type} {Γ : Context α} {s n : α → ℕ}
    {owner : ∀ a, Fin (n a) → ℕ} {i : α → ℕ}
    {p r : ∀ a, Perm (n a)} {t : ∀ a, Perm (s a)}

theorem mask_word (hn : Num Γ n) (hi : Num Γ i)
    (ho : Word Γ (fun a => (Codec.nat.vector (n a)).put (owner a)))
    (hp : Scan.Table Γ p) (hr : ∀ a j, r a j = if owner a j = i a then p a j else j) :
    Scan.Table Γ r := by
  let j := Num.finIndex Γ n
  have own : Num (Γ.bindFin n) (fun b => owner b.1 b.2) :=
    ((ho.liftFin n).field (j.add (Num.const _ 1))).congr
      fun b => field_vector (owner b.1) b.2
  have image := (hp.liftFin n).apply (j := Sigma.snd) j
  apply Scan.table hn
  apply (own.iteEq (hi.liftFin n) image j).congr
  intro b
  rw [hr]
  split <;> rfl

theorem patch_word (hs : Num Γ s) (hn : Num Γ n) (hi : Num Γ i)
    (ho : Word Γ (fun a => (Codec.nat.vector (n a)).put (owner a)))
    (hp : Scan.Table Γ (fun a => Factor.encodeColumn (s a) (n a) (t a,p a)))
    (hr : ∀ a j, r a j = if owner a j = i a then p a j else j) :
    Scan.Table Γ (fun a => Factor.encodeColumn (s a) (n a) (t a,r a)) := by
  have hv := Factor.unpack (p := fun a => (t a,p a)) hs hn hp
  exact Factor.pack hs hn ⟨hv.left,mask_word hn hi ho hv.right hr⟩

theorem cut_word {k : α → ℕ} {G Q : α → Type} [∀ a, Group (G a)] [∀ a, Group (Q a)]
    (P : ∀ a, Linked.Projection (G a) (Q a) (Fin (k a)) (Fin (n a)))
    (j : ∀ a, Fin (k a)) (g : ∀ a, (P a).top.ker) (hn : Num Γ n)
    (hj : Num Γ (fun a => (j a).val))
    (ho : Word Γ (fun a => (Codec.nat.vector (n a)).put (fun p => ((P a).owner p).val)))
    (hp : Scan.Table Γ (fun a => (P a).points (g a).val)) :
    Scan.Table Γ (fun a => (P a).cut (j a) (g a)) := by
  apply mask_word (owner := fun a p => ((P a).owner p).val) hn hj ho hp
  intro a x
  split
  · exact (P a).cut_inside (j a) (g a) (Fin.ext ‹_›)
  rename_i hf
  exact (P a).cut_outside (j a) (g a) (fun e => hf (congrArg Fin.val e))

end GI.RAM.Quartic.Aligned.Common
