module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Packet
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Protocol
public import Isomorphism.First.Caller.Meet.Compatibility
public import Isomorphism.First.Quartic.Ordinary.Layers.Options

@[expose] public section

/-!
# One-block intersections inside a table

The shared table port accepts the original pair of cosets. Insert
one fixed point to form the wreath action, then remove that point in
the returned numbering and apply the table compressor. No generator
list is sorted, deduplicated or rearranged by the adapter.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.Tables GI.Quartic.OrdinaryRAM.Regular.Layers

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    (R : ∀ i, Numbered (d i) (s i) (G i))

theorem shrinkWord (z : ∀ i, Answer (G i)) (hs : Num Γ s)
    (h : Word Γ (fun i => Pullback.reply (R i).action (z i))) :
    Word Γ (fun i => Pullback.reply (R i).action (shrink (R i) (z i))) :=
  QuarticProjection.Cyclic.shorten (fun i => (R i).action) (fun i => (R i).injective)
    (fun i => Fibers.member (R i)) (fun i => Fibers.member_spec (R i)) z hs h

theorem paddedWord (z : ∀ i, GeneratorCoset (G i)) (hs : Num Γ s)
    (h : Word Γ (fun i => Pullback.coset (R i).action (z i))) :
    Word Γ (fun i => Pullback.coset (Meet.padded (R i))
      (((z i).project (Pair.embed (G i))).project
        (Wreath.map (Fin 1) (MonoidHom.inl (G i) (noExtra (d i)).group)))) := by
  apply (Meet.pad_word hs h).congr
  intro i
  have he := Meet.pad_eq (Meet.linked_expand (R i) (z i)) []
  rw [List.append_nil] at he
  rw [Pullback.coset,Pullback.coset,Meet.project_twice,Meet.project_twice]
  exact he

variable (hd : ∀ i, 1 ≤ d i) (a b : ∀ i, GeneratorCoset (G i))

theorem pairWord (hs : Num Γ s) (gens : PermList Γ (fun i => (R i).gens.map (R i).action))
    (ha : Word Γ (fun i => Pullback.coset (R i).action (a i)))
    (hb : Word Γ (fun i => Pullback.coset (R i).action (b i))) :
    Word Γ (fun i => (Ordinary.Table.request (R i)
      (Pair.request (hd i) (a i) (b i)).overBase).encode) :=
  requestWord R (fun i => (Pair.request (hd i) (a i) (b i)).overBase)
    ⟨Num.const _ 1,hs,Num.const _ 0⟩ gens (PermList.empty _)
    (paddedWord R a hs ha) (paddedWord R b hs hb)

theorem strippedWord (z : ∀ i, Option (GeneratorCoset (Meet.Source (d i) (G i))))
    (hs : Num Γ s) (hz : Word Γ (fun i => Pullback.reply (Meet.padded (R i)) (z i))) :
    Word Γ (fun i => Pullback.reply (R i).action
      ((z i).map (GeneratorCoset.project (Meet.project (d i) (G i))))) := by
  let n := fun i => 1 + 1 * (s i + (noExtra (d i)).degree)
  have hn : Num Γ n := (Num.const Γ 1).add ((Num.const Γ 1).mul hs)
  let c := fun i => (z i).getD ⟨[],1⟩
  have parts := Pullback.content (fun i => Meet.padded (R i)) z hn hz
  have delivered : Word Γ (fun i => Pullback.coset (Meet.reduce (R i)) (c i)) := by
    apply (Meet.strip_word hs parts).congr
    intro i
    have he := Meet.strip_eq (Meet.linked_reduce (R i) (c i)) []
    rw [List.append_nil] at he
    exact he
  apply (hz.iteTop ((Word.bit Γ true).append delivered) (Word.bit Γ false)).congr
  intro i
  dsimp only [c]
  cases z i with
  | none => rfl
  | some v =>
    simp only [Pullback.reply,Option.map_some,Meet.project_twice]
    rfl

theorem pairRead (hs : Num Γ s)
    (z : ∀ i, (Pair.request (hd i) (a i) (b i)).overBase.Reply)
    (hz : Word Γ (fun i => Pullback.reply (Meet.padded (R i)) (z i))) :
    Word Γ (fun i => Pullback.reply (R i).action (Pair.read (R i) (hd i) (a i) (b i) (z i))) := by
  apply (shrinkWord R _ hs (strippedWord R z hs hz)).congr
  intro i
  rw [Graph.FirstPlans.Frame.Orbits.Meet.read_eq]

end GI.Quartic.TableRAM
