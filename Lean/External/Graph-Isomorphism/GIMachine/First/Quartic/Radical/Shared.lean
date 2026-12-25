module

public import GIMachine.First.Quartic.Radical.Parents

@[expose] public section

/-!
# Completing the shared action header

The compact input to a single transitive calculation supplies only the
parent vector and point columns. Expand these into the two labelled
action lists expected by the recursive evaluator.
-/

namespace GI.RAM.First.Quartic.Transitive

open Formula GI.Tables GI.Faithful

def raw {H : Type} [Group H] {d p n m : ℕ} (R : Numbered d p H)
    {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)} (P : Layer ρ σ) :=
  Codec.nat.put p ++ (Codec.nat.put n ++ (Codec.nat.put m ++
    (Restriction.parents P ++ Restriction.columns R ρ)))

theorem after_vector {n : ℕ} (v : Fin n → ℕ) (tail : Bits) :
    afterFields ((Codec.nat.vector n).put v ++ tail) (n+1) = tail := by
  change afterFields ((Codec.nat.put (List.ofFn v).length ++ fields (List.ofFn v)) ++ tail) _ = _
  rw [List.append_assoc,Restrict.after_succ]
  simpa only [Nat.add_zero,List.length_ofFn,afterFields] using
    Restrict.after_unary (List.ofFn v) tail 0

variable {α : Type} {Γ : Context α} {d p n m : α → ℕ}
    {H : α → Type} [∀ i, Group (H i)]
    {ρ : ∀ i, RightAction (H i) (Fin (n i))} {σ : ∀ i, RightAction (H i) (Fin (m i))}
    (R : ∀ i, Numbered (d i) (p i) (H i)) (P : ∀ i, Layer (ρ i) (σ i))

theorem shared (h : Word Γ (fun i => raw (R i) (P i))) :
    Num Γ m ∧ Word Γ (fun i => Restriction.shared (R i) (P i)) := by
  unfold raw at h
  obtain ⟨hp,h⟩ := First.Labels.readNat h
  obtain ⟨hn,h⟩ := First.Labels.readNat h
  obtain ⟨hm,h⟩ := First.Labels.readNat h
  have lo : Word Γ (fun i => Restriction.columns (R i) (ρ i)) :=
    (h.afterFields (hn.add (Num.const _ 1))).congr (fun _ => after_vector _ _)
  have par : Word Γ (fun i => Restriction.parents (P i)) :=
    (Restrict.before_word h lo).congr (fun _ => Restrict.before_append _ _)
  have hi := parent_batch P hn hm par R hp lo
  exact ⟨hm,hp.put.append (hn.put.append (hm.put.append
    (First.Labels.writePair par (First.Labels.writePair lo hi))))⟩

end GI.RAM.First.Quartic.Transitive
