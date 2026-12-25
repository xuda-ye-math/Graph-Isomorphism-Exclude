module

public import GIMachine.Quartic.Aligned.Joined.Profile
public import GIMachine.Quartic.Aligned.Joined.Patches
public import GIMachine.Quartic.Aligned.Common.Compile

@[expose] public section

/-!
# Initial packet normalization on the bit-register machine

The program consumes the immutable row header and a compressed coset.
It computes the full row closure, duplicates its homogeneous action
and runs the canonical compressor. No test oracle is used in this step.
-/

noncomputable section

namespace GI.RAM.QuarticJoined

open Formula First First.Image GI.Faithful GI.Faithful.Linked

namespace Layout

variable (D : Layout)

open GI.RAM.Quartic.Aligned.Common

variable {α : Type} {Γ : Context α} {L : α → Layout} {tail : α → Bits}
    {z : ∀ a, (L a).Coset} (H : Display Γ L tail)

include H in
theorem Display.grow_list (hz : Word Γ (fun a => (L a).cosetWord (z a))) :
    PermList Γ (fun a => ((L a).grow (z a)).generators) := by
  have ht := H.s.add H.n
  have h := genes_word L z H.s H.n (H.read hz).1
  have t := total_word L z H.s H.n H.owner H.k h
  exact (Diagonal.copy_list ht t).compressed (ht.add ht)

include H in
theorem Display.normalize (hz : Word Γ (fun a => (L a).cosetWord (z a))) :
    Word Γ (fun a => (L a).normalized (tail a) (z a)) :=
  (Fields.frame_word H.root).append (Word.append (H.grow_list hz) (H.read hz).2)

theorem normalize_word (h : Word Γ (fun a => (L a).state (tail a) (z a))) :
    Word Γ (fun a => (L a).normalized (tail a) (z a)) :=
  (state_read h).1.normalize (state_read h).2

structure Normalizer where
  code : ℕ → Program
  factor : ℕ
  power : ℕ
  run : ∀ k (L : Layout) tail z s, high k s →
    RunsTo (code k) (s.set 0 (L.state tail z)) (s.set 0 (L.normalized tail z))
      (factor*((L.state tail z).length+1)^power)

theorem normalizer_exists : Nonempty Normalizer := by
  let I := Σ L : Layout, Bits × L.Coset
  let u := fun i : I => i.1.state i.2.1 i.2.2
  let v := fun i : I => i.1.normalized i.2.1 i.2.2
  have h : ∀ {α : Type} {Γ : Context α} (a : α → I),
      Word Γ (fun t => u (a t)) → Word Γ (fun t => v (a t)) :=
    fun a => normalize_word (L := fun t => (a t).1)
      (tail := fun t => (a t).2.1) (z := fun t => (a t).2.2)
  obtain ⟨P,A,b,run⟩ := compile_family u v h
  exact ⟨P,A,b,fun k L tail z => run k ⟨L,tail,z⟩⟩

end Layout
end GI.RAM.QuarticJoined
