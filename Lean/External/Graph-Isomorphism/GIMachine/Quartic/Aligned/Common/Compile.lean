module

public import GIMachine.First.Restrict.Single

@[expose] public section

/-!
# Compiling a family with a large semantic index

Only the bit words are machine inputs and outputs. Restrict to the
graph of the family in pairs of words, choose one semantic index for
each pair, and use the ordinary small-index compiler. Every original
index occurs through its input and output pair.
-/

namespace GI.RAM.Quartic.Aligned.Common

open Formula First

theorem compile_family {I : Type*} (u v : I → Bits)
    (h : ∀ {α : Type} {Γ : Context α} (a : α → I),
      Word Γ (fun x => u (a x)) → Word Γ (fun x => v (a x))) :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ k i s, high k s →
      RunsTo (P k) (s.set 0 (u i)) (s.set 0 (v i)) (A*((u i).length+1)^b) := by
  let S := {p : Bits × Bits // ∃ i, (u i,v i) = p}
  let lift := fun p : S => Classical.choose p.property
  have hin (p : S) : u (lift p) = p.val.1 :=
    congrArg Prod.fst (Classical.choose_spec p.property)
  have hout (p : S) : v (lift p) = p.val.2 :=
    congrArg Prod.snd (Classical.choose_spec p.property)
  let w := fun p : S => p.val.1
  have W := (h lift ((Restrict.input w).congr fun p => (hin p).symm)).congr hout
  obtain ⟨P,A,b,run⟩ := Restrict.single_program W
  exact ⟨P,A,b,fun k i => run k ⟨(u i,v i),i,rfl⟩⟩

end GI.RAM.Quartic.Aligned.Common
