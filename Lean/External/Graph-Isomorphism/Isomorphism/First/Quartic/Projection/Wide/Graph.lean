module

public import GIMachine.First.Quartic.Projection.Wide.Model
public import Isomorphism.First.Quartic.Projection.Cyclic.Pairs

@[expose] public section

/-!
# Preparing a graph comparison on matched pairs

First restrict a coset to the matching subgroup without changing its
numbered table. The second copy of each generator and representative
is its diagonal image. On return only the first copy is retained.
-/

namespace GI.RAM.QuarticProjection.Wide

open GI.Faithful Formula First First.Image ShortRead

theorem typed {G : Type} [Group G] {n : ℕ} (u : G →* Perm n)
    (A : Subgroup G) (p : GeneratorCoset G) (hp : p.solutions ⊆ A) :
    Pullback.coset u p = Pullback.coset (u.comp A.subtype) (CompareGraph.typed p hp) := by
  have map : (Service.liftList A p.generators (CompareGraph.holds p hp)).map (u.comp A.subtype)
      = p.generators.map u := by
    rw [show ⇑(u.comp A.subtype) = u ∘ A.subtype from rfl, ← List.map_map,Service.liftList_map]
  simp only [Pullback.coset,Payload.cosetCodec,Codec.via,Codec.pair,GeneratorCoset.project,
    CompareGraph.typed,map]
  rfl

variable {α : Type} {Γ : Context α} {d : α → ℕ} {t : ∀ a, TopQuestion (d a)}

theorem diagonal (g : ∀ a, (t a).matching)
    (hn : Num Γ (fun a => (t a).points))
    (hg : Scan.Table Γ (fun a => action (t a) (g a))) :
    Scan.Table Γ (fun a => Wreath.square (action (t a)) (CompareGraph.pair (t a).diagonal (g a))) := by
  have u := (Cyclic.blocks (u := fun a => (t a).faithful) (fun a => (g a).val) hn hg).1
  exact block_table (hn.add hn) (hn.add hn) hg (block_table hn hn u u)

theorem graph (p : ∀ a, GeneratorCoset ((t a).Source × (t a).Source))
    (hp : ∀ a, (p a).solutions ⊆ (t a).matching)
    (hn : Num Γ (fun a => (t a).points))
    (h : Word Γ (fun a => Pullback.coset (Wreath.square (t a).faithful) (p a))) :
    Word Γ (fun a => Pullback.coset (Wreath.square (action (t a)))
      ((CompareGraph.typed (p a) (hp a)).project (CompareGraph.pair (t a).diagonal))) := by
  let c := fun a => CompareGraph.typed (p a) (hp a)
  let l := fun a => (c a).generators
  let k := fun a => (l a).length
  let u := fun a => action (t a)
  let v := fun a => (Wreath.square (u a)).comp (CompareGraph.pair (t a).diagonal)
  have hc := h.congr (fun a => typed _ _ (p a) (hp a))
  obtain ⟨gens,rep⟩ := Pullback.parts u c (hn.add hn) hc
  have letters := Atom.Probe.entries (l := l) (f := fun a => u a) gens (hn.add hn)
  have rows := Atom.Probe.mapTables (l := l) (f := fun a => v a)
    (Atom.Probe.count (l := l) (f := fun a => u a) gens)
    (diagonal (t := fun z : Σ a, Fin (k a) => t z.1)
      (fun z => (l z.1).get z.2) (hn.liftFin k) letters)
  have r := diagonal (t := t) (fun a => (c a).rep) hn rep
  apply (Word.append rows r).congr
  intro a
  simp only [Pullback.coset,Payload.cosetCodec,Codec.via,Codec.pair,GeneratorCoset.project,
    List.map_map]
  rfl

theorem project_back {G : Type} [Group G] {n : ℕ} (u : G →* Perm n)
    (A : Subgroup G) (p : GeneratorCoset (A × A)) :
    Pullback.coset (u.comp A.subtype) (p.project (MonoidHom.fst _ _)) =
      Pullback.coset u (p.project (CompareGraph.back A)) := by
  simp only [Pullback.coset,Payload.cosetCodec,Codec.via,Codec.pair,GeneratorCoset.project,
    List.map_map]
  rfl

theorem ungraph {G : α → Type} [∀ a, Group (G a)]
    {n : α → ℕ} (u : ∀ a, G a →* Perm (n a)) (A : ∀ a, Subgroup (G a))
    (r : ∀ a, Option (GeneratorCoset (A a × A a))) (hn : Num Γ n)
    (hr : Word Γ (fun a => Pullback.reply (Wreath.square ((u a).comp (A a).subtype)) (r a))) :
    Word Γ (fun a => Pullback.reply (u a) ((r a).map (GeneratorCoset.project
      (CompareGraph.back (A a))))) := by
  let c := fun a => (r a).getD ⟨[],1⟩
  let v := fun a => (u a).comp (A a).subtype
  have first := Pullback.first v c hn
    (Pullback.content (fun a => Wreath.square (v a)) r (hn.add hn) hr)
  have back := first.congr fun a => project_back (u a) (A a) (c a)
  apply (hr.iteTop ((Word.bit Γ true).append back) (Word.bit Γ false)).congr
  intro a
  dsimp only [c]
  cases r a <;> rfl

end GI.RAM.QuarticProjection.Wide
