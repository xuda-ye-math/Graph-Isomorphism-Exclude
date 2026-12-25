module

public import Isomorphism.First.Quartic.Projection.Cyclic.Pairs
public import GIMachine.First.Quartic.Projection.Cyclic.Matches
public import GIReduce.Bound.Layers.Compare

@[expose] public section

/-!
# Numbering a graph of matched pairs

The incoming coset lives on two copies of the faithful domain.
Its graph uses four copies. On every generator and the representative,
the first two copies repeat the left permutation, and the last two
preserve the original pair. Projection reads just that final pair.
-/

namespace GI.RAM.QuarticProjection.Inflation.Marked

open GI.Faithful Formula First First.Image ShortRead

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
    {G : α → Type} [∀ a, Group (G a)]
    (u : ∀ a, G a →* Perm (n a)) (v : ∀ a, G a →* Perm (m a))

theorem renumber (p : ∀ a, GeneratorCoset (G a)) (hn : Num Γ n)
    (table : ∀ {β : Type} {Δ : Context β} (e : β → α) (g : ∀ b, G (e b)),
      Inclusion Γ Δ e → Scan.Table Δ (fun b => u (e b) (g b)) →
        Scan.Table Δ (fun b => v (e b) (g b)))
    (hp : Word Γ (fun a => Pullback.coset (u a) (p a))) :
    Word Γ (fun a => Pullback.coset (v a) (p a)) := by
  obtain ⟨gens,rep⟩ := Pullback.parts u p hn hp
  let l := fun a => (p a).generators
  have ht := Atom.Probe.entries (l := l) (f := fun a => u a) gens hn
  have h := table (Δ := Γ.bindFin fun a => (l a).length) Sigma.fst
    (fun z => (l z.1).get z.2) ⟨some,fun _ _ => rfl⟩ ht
  have hg := Atom.Probe.mapTables (l := l) (fun a => v a)
    (Atom.Probe.count (l := l) (f := fun a => u a) gens) h
  have hr := table (Δ := Γ) id (fun a => (p a).rep) ⟨id,fun _ _ => rfl⟩ rep
  exact Word.append hg hr

theorem typed (A : ∀ a, Subgroup (G a)) (p : ∀ a, GeneratorCoset (G a))
    (ha : ∀ a, (p a).solutions ⊆ A a)
    (hp : Word Γ (fun a => Pullback.coset (u a) (p a))) :
    Word Γ (fun a => Pullback.coset ((u a).comp (A a).subtype)
      (CompareGraph.typed (p a) (ha a))) := by
  apply hp.congr
  intro a
  apply congrArg (Payload.cosetCodec _).put
  apply congrArg (fun l => GeneratorCoset.mk l (u a (p a).rep))
  exact (congrArg (List.map (u a)) (Service.liftList_map (A a)
      (p a).generators (CompareGraph.holds (p a) (ha a)) )).symm.trans (List.map_map ..)

theorem project {K : α → Type} [∀ a, Group (K a)]
    (f : ∀ a, K a →* G a) (p : ∀ a, GeneratorCoset (K a))
    (hp : Word Γ (fun a => Pullback.coset ((u a).comp (f a)) (p a))) :
    Word Γ (fun a => Pullback.coset (u a) ((p a).project (f a))) := by
  apply hp.congr
  intro a
  simp only [Pullback.coset,GeneratorCoset.project,List.map_map]
  rfl

theorem second (p : ∀ a, GeneratorCoset (G a × G a)) (hn : Num Γ n)
    (hp : Word Γ (fun a => Pullback.coset (Wreath.square (u a)) (p a))) :
    Word Γ (fun a => Pullback.coset ((u a).comp (MonoidHom.snd _ _)) (p a)) := by
  refine renumber (fun a => Wreath.square (u a)) _ p (hn.add hn) ?_ hp
  intro β Δ e g inc hg
  exact (Cyclic.blocks (u := fun b => u (e b)) g (hn.weaken inc) hg).2

end GI.RAM.QuarticProjection.Inflation.Marked
