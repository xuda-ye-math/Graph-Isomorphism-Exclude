module

public import Isomorphism.LogSquared.ExplicitReady
public import Isomorphism.First.Quartic.First.Linear.Jobs.Transport.Cursor
public import GIMachine.First.Labels.Transform

@[expose] public section

/-!
# Reading the external quotient presentation

The degree parameter, cover degree, generator list and denominator
are all read from the input. The remaining suffix starts at the tag.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Explicit.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Quartic.Large.Linear.Jobs.Transport

variable {α β : Type} {Γ : Context α} {v n : α → ℕ} {c : ∀ i, Cover (Fin (v i))}

structure Given (Γ : Context α) {v : α → ℕ} (c : ∀ i, Cover (Fin (v i))) : Prop where
  degree : Num Γ v
  gens : PermList Γ (fun i => (c i).generators.map (c i).group.subtype)
  relations : PermList Γ (fun i => (c i).relations.map (c i).group.subtype)

theorem Given.pull (h : Given Γ c) (f : β → α) : Given (Γ.reindex f) (fun i => c (f i)) :=
  ⟨h.degree.reindex f,Word.reindex h.gens f,Word.reindex h.relations f⟩

theorem readList {l : ∀ i, List (Perm (v i))} {tail : α → Bits}
    (h : Word Γ (fun i => (Codec.permutation (v i)).list.put (l i) ++ tail i)) :
    PermList Γ l ∧ Word Γ tail :=
  Cursor.cut (x := l) (fun i => (Cursor.perm (v i)).list) h

theorem read {d : α → ℕ} {q : ∀ i, Request (c i)}
    (h : Word Γ (fun i => input (d i) (c i) (q i))) :
    Num Γ d ∧ Given Γ c ∧ Word Γ (fun i => body (c i) (q i)) := by
  simp only [input,List.append_assoc] at h
  obtain ⟨hd,h⟩ := readNat h
  obtain ⟨hv,h⟩ := readNat h
  obtain ⟨hg,h⟩ := readList h
  obtain ⟨hr,h⟩ := readList h
  exact ⟨hd,⟨hv,hg,hr⟩,h⟩

end GI.LogSquared.Explicit.Wire
end
