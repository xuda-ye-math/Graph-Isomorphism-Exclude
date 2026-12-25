module

public import GIMachine.Quartic.Aligned.Joined.Record

@[expose] public section

/-!
# Compiling both rejection branches and the successful preparation

Both paired answers are already on the wire on entry. The written
selector word does not depend on the hidden semantic validity proofs.
-/

noncomputable section

namespace GI.RAM.QuarticJoined

open Formula First First.Image GI.Faithful GI.Faithful.Linked

namespace Layout

variable (D : Layout)

open GI.RAM.Quartic.Aligned.Common

abbrev Reply := Answer D.Y

def view (a : D.Reply) := response D.M.action a

def before (tail : Bits) (z : D.Coset) (a : D.Reply) :=
  Driver.frame (D.state tail z) ++ D.view a

def after (tail : Bits) (z : D.Coset) (a b : D.Reply) :=
  Driver.frame (D.before tail z a) ++ D.view b

variable {α : Type} {Γ : Context α} {L : α → Layout} {tail : α → Bits}
    {z l : ∀ i, (L i).Coset} {a b : ∀ i, (L i).Reply}

theorem split_option (out : ∀ i, (L i).Reply → Bits)
    (h : Word Γ (fun i => (L i).view (a i)))
    (hn : ∀ i, out i none = [false])
    (hy : ∀ {β : Type} (e : β → α) (x : ∀ j, (L (e j)).Coset),
      Word (Γ.reindex e) (fun j => (L (e j)).cosetWord (x j)) →
      Word (Γ.reindex e) (fun j => out (e j) (some (x j)))) :
    Word Γ (fun i => out i (a i)) := by
  apply cases_word (P := fun i => a i = none)
    (response_empty (ρ := fun i => (L i).M.action) (w := a) h)
  · apply (Word.bit _ false).congr
    intro i
    exact (hn i.val).symm.trans (congrArg (out i.val) i.property.symm)
  let e := @Subtype.val α (fun i => ¬a i = none)
  let w := fun i : {i // ¬a i = none} => (a i.val).get (Option.ne_none_iff_isSome.mp i.property)
  have he (i : {i // ¬a i = none}) : some (w i) = a i.val := Option.some_get _
  have hv := (h.reindex e).congr (fun i => congrArg (L (e i)).view (he i).symm)
  exact (hy e w (hv.drop (Num.const _ 1))).congr (fun i => congrArg (out (e i)) (he i))

variable (H : Display Γ L tail) (hz : Word Γ (fun i => (L i).cosetWord (z i)))

include H hz in
theorem Display.second (hl : Word Γ (fun i => (L i).cosetWord (l i)))
    (hb : Word Γ (fun i => (L i).view (b i))) :
    Word Γ (fun i => (L i).select (tail i) (z i) (some (l i)) (b i)) := by
  apply split_option (L := L) (a := b)
    (fun i => (L i).select (tail i) (z i) (some (l i))) hb (fun _ => rfl)
  intro β e y hy
  exact (H.reindex e).record_word (hz.reindex e) (hl.reindex e) hy

include H hz in
theorem Display.both (ha : Word Γ (fun i => (L i).view (a i)))
    (hb : Word Γ (fun i => (L i).view (b i))) :
    Word Γ (fun i => (L i).select (tail i) (z i) (a i) (b i)) := by
  apply split_option (L := L) (a := a)
    (fun i w => (L i).select (tail i) (z i) w (b i)) ha (fun _ => rfl)
  intro β e y hy
  exact (H.reindex e).second (hz.reindex e) hy (hb.reindex e)

theorem select_word (h : Word Γ (fun i => (L i).after (tail i) (z i) (a i) (b i))) :
    Word Γ (fun i => (L i).select (tail i) (z i) (a i) (b i)) := by
  obtain ⟨ha,hb⟩ := Fields.split (w := fun i => (L i).before (tail i) (z i) (a i))
    (tail := fun i => (L i).view (b i)) h
  obtain ⟨ht,ha'⟩ := Fields.split (w := fun i => (L i).state (tail i) (z i))
    (tail := fun i => (L i).view (a i)) ha
  obtain ⟨hs,hz⟩ := state_read ht
  exact hs.both hz ha' hb

structure Preparation where
  code : ℕ → Program
  factor : ℕ
  power : ℕ
  run : ∀ k (L : Layout) tail z a b s, high k s →
    RunsTo (code k) (s.set 0 (L.after tail z a b)) (s.set 0 (L.select tail z a b))
      (factor*((L.after tail z a b).length+1)^power)

theorem preparation_exists : Nonempty Preparation := by
  let I := Σ L : Layout, Bits × L.Coset × L.Reply × L.Reply
  let u := fun i : I => i.1.after i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2
  let v := fun i : I => i.1.select i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2
  have h : ∀ {α : Type} {Γ : Context α} (f : α → I),
      Word Γ (fun t => u (f t)) → Word Γ (fun t => v (f t)) :=
    fun f => select_word (L := fun t => (f t).1) (tail := fun t => (f t).2.1)
      (z := fun t => (f t).2.2.1) (a := fun t => (f t).2.2.2.1) (b := fun t => (f t).2.2.2.2)
  obtain ⟨P,A,b,run⟩ := compile_family u v h
  exact ⟨P,A,b,fun k L tail z x y => run k ⟨L,tail,z,x,y⟩⟩

end Layout
end GI.RAM.QuarticJoined
