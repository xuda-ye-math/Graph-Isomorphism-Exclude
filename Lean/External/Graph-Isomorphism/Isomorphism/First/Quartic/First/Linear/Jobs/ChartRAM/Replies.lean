module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Restriction
public import Isomorphism.First.Alternative.Short.Pullback.Finish
public import GIReduce.Abelian.Preliminary.Cover.Pull

@[expose] public section

/-!
# Operations on optional coset answers

The tag is copied independently of the payload. Default values are
used only to evaluate a formula on the absent branch. The final
selection drops them from its output.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service

open GI.RAM.ShortRead.Pullback
open GI.RAM.First.Quartic.Inflation.Affine.Principal

namespace Replies

variable {α : Type} {Γ : Context α} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
    {m n : α → ℕ} (u : ∀ i, G i →* Perm (m i)) (v : ∀ i, H i →* Perm (n i))
    (hu : ∀ i, Function.Injective (u i)) (hv : ∀ i, Function.Injective (v i))
    (hm : Num Γ m) (hn : Num Γ n)


include hm hn in
theorem pullAnswer (f : ∀ i, G i →* H i) (p : ∀ i, GeneratorCoset (G i))
    (b : ∀ i, Option (GeneratorCoset (H i)))
    (hp : Word Γ (fun i => coset (u i) (p i)))
    (hq : Word Γ (fun i => coset ((v i).comp (f i)) (p i)))
    (hb : Word Γ (fun i => reply (v i) (b i))) :
    Word Γ (fun i => reply (u i)
      ((Lifts.compute (u i) (v i) (hu i) (hv i) (f i) (p i).generators).pullAnswer
        (p i).rep (b i))) := by
  let c := fun i => (b i).getD ⟨[],1⟩
  have h := pull u v hu hv f p c hm hn hp hq (content v b hn hb)
  apply (hb.iteTop ((Word.bit _ true).append h) (Word.bit _ false)).congr
  intro i
  dsimp only [c]
  cases b i <;> rfl

include hm in
theorem exit (b : ∀ i, Option (GeneratorCoset (G i × G i)))
    (hb : Word Γ (fun i => reply (Wreath.square (u i)) (b i))) :
    Word Γ (fun i => reply (u i) (GI.Abelian.Preliminary.exit (b i))) := by
  let c := fun i => (b i).getD ⟨[],1⟩
  have h := first u c hm (content (fun i => Wreath.square (u i)) b (hm.add hm) hb)
  apply (hb.iteTop ((Word.bit _ true).append h) (Word.bit _ false)).congr
  intro i
  dsimp only [c]
  cases b i <;> rfl

include hm in
theorem saturate (N : ∀ i, List (G i)) (p : ∀ i, GeneratorCoset (G i))
    (hN : PermList Γ (fun i => (N i).map (u i)))
    (hp : Word Γ (fun i => coset (u i) (p i))) :
    Word Γ (fun i => coset (u i) (GI.Abelian.Preliminary.Cover.saturate (N i) (p i))) := by
  obtain ⟨hg,hr⟩ := parts u p hm hp
  apply (Word.append (hg.append hN) hr).congr
  intro i
  simp only [GI.Abelian.Preliminary.Cover.saturate,coset,Payload.cosetCodec,Codec.pair,Codec.via,GeneratorCoset.project,
    List.map_append]

end Replies
end GI.Quartic.Large.Linear.Jobs.ChartRAM

