module

public import Isomorphism.First.Quartic.Ordinary.Pairs.Base
public import Isomorphism.First.Quartic.Projection.Cyclic.Pairs

@[expose] public section

/-!
# Translating numbered coset answers without recompression

The substitution is performed at every generator index and once
at the representative. No positivity assumption is needed for an
optional answer, and the empty answer keeps its one-bit tag.
-/

namespace GI.Quartic.Large.Linear.Engine.Pairs

open GI.RAM GI.RAM.Formula GI.RAM.First GI.Faithful GI.RAM.ShortRead

variable {α : Type} {Γ : Context α} {G : α → Type} [∀ a, Group (G a)] {n m : α → ℕ}

theorem transport (u : ∀ a, G a →* Perm (n a)) (v : ∀ a, G a →* Perm (m a))
    (y : ∀ a, Option (GeneratorCoset (G a))) (hn : Num Γ n)
    (f : ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
      ∀ g : ∀ b, G (e b), Scan.Table Δ (fun b => u (e b) (g b)) →
        Scan.Table Δ (fun b => v (e b) (g b)))
    (hy : Word Γ (fun a => Pullback.reply (u a) (y a))) :
    Word Γ (fun a => Pullback.reply (v a) (y a)) := by
  let c := fun a => (y a).getD ⟨[],1⟩
  let l := fun a => (c a).generators
  let k := fun a => (l a).length
  obtain ⟨gens,rep⟩ := Pullback.parts u c hn (Pullback.content u y hn hy)
  have len := Atom.Probe.count (l := l) (f := fun a => u a) gens
  have data := Atom.Probe.entries (l := l) (f := fun a => u a) gens hn
  have inc : Inclusion Γ (Γ.bindFin k) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have letters := Atom.Probe.mapTables (l := l) (n := m) (fun a => v a) len
    (f Sigma.fst inc (fun z => (l z.1).get z.2) data)
  have value := f id (Δ := Γ) ⟨id,fun _ _ => rfl⟩ (fun a => (c a).rep) rep
  have h : Word Γ (fun a => Pullback.coset (v a) (c a)) := Word.append letters value
  apply (hy.iteTop ((Word.bit Γ true).append h) (Word.bit Γ false)).congr
  intro a
  dsimp only [c]
  cases y a <;> rfl

theorem reply (x : α → Sample) (y : ∀ i, (x i).t.Reply)
    (hn : Num Γ (fun i => (x i).j.degree)) :
    AtReply Γ x y ↔ Word Γ (fun i => Second.answer (x i).t (y i)) := by
  let u := fun i => (x i).base
  let v := fun i => (x i).t.faithful
  constructor
  · exact transport u v y hn
      (fun e inc g hg => toFull (fun b => x (e b)) g (hn.weaken inc) hg)
  exact transport v u y (points x hn)
    (fun e inc g hg => toBase (fun b => x (e b)) g (hn.weaken inc) hg)

end GI.Quartic.Large.Linear.Engine.Pairs
