module

public import Isomorphism.First.Quartic.Projection.Cyclic.Pairs
public import Isomorphism.First.Quartic.Diagonal.Square

@[expose] public section

/-!
# Pulling back a numbered answer and shortening the result

The supplied words describe a single coset on the original group and
its image via the projection. No correctness of the answer is assumed.
We preserve the success tag and use the very same list and representative
as the mathematical lift, including the appended kernel.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Paired

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.RAM.ShortRead

variable {α : Type} {Γ : Formula.Context α}
    {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
    {d m n : α → ℕ} (R : ∀ i, Numbered (d i) (m i) (G i))
    (v : ∀ i, H i →* Perm (n i)) (hv : ∀ i, Function.Injective (v i))
    (f : ∀ i, G i →* H i)

theorem shorten (b : ∀ i, Option (GeneratorCoset (G i))) (hm : Num Γ m)
    (hb : Word Γ (fun i => Pullback.reply (R i).action (b i))) :
    Word Γ (fun i => Pullback.reply (R i).action (Tables.shrink (R i) (b i))) :=
  QuarticProjection.Cyclic.shorten (fun i => (R i).action) (fun i => (R i).injective)
    (fun i => Tables.Fibers.member (R i)) (fun i => Tables.Fibers.member_spec (R i)) b hm hb

theorem pull (p : ∀ i, GeneratorCoset (G i)) (b : ∀ i, Option (GeneratorCoset (H i)))
    (hm : Num Γ m) (hn : Num Γ n)
    (hp : Word Γ (fun i => Pullback.coset (R i).action (p i)))
    (hq : Word Γ (fun i => Pullback.coset ((v i).comp (f i)) (p i)))
    (hb : Word Γ (fun i => Pullback.reply (v i) (b i))) :
    Word Γ (fun i => Pullback.reply (R i).action (Tables.shrink (R i)
      ((Lifts.compute (R i).action (v i) (R i).injective (hv i) (f i)
        (p i).generators).pullAnswer (p i).rep (b i)))) := by
  apply shorten R _ hm
  have h := Pullback.pull (fun i => (R i).action) v (fun i => (R i).injective)
    hv f p (fun i => (b i).getD ⟨[],1⟩) hm hn hp hq (Pullback.content v b hn hb)
  apply (hb.iteTop ((Word.bit Γ true).append h) (Word.bit Γ false)).congr
  intro i
  cases b i <;> rfl

theorem project (u : ∀ i, G i →* Perm (n i))
    (b : ∀ i, Option (GeneratorCoset (G i))) (h : ∀ i, u i = (v i).comp (f i))
    (hb : Word Γ (fun i => Pullback.reply (u i) (b i))) :
    Word Γ (fun i => Pullback.reply (v i) ((b i).map (GeneratorCoset.project (f i)))) := by
  apply hb.congr
  intro i
  rw [h]
  cases b i with
  | none => rfl
  | some y =>
    simp only [Pullback.reply,Option.map_some,GeneratorCoset.project,List.map_map]
    rfl

theorem all (u : ∀ i, G i →* Perm (n i)) (s : ∀ i, List (G i))
    (hn : Num Γ n) (hs : PermList Γ (fun i => (s i).map (u i))) :
    Word Γ (fun i => Pullback.coset (u i) ⟨s i,1⟩) := by
  apply Word.congr (Word.append hs (Scan.Table.identity hn))
  intro i
  simp only [Pullback.coset,GeneratorCoset.project,map_one]
  rfl

end GI.Quartic.OrdinaryRAM.Regular.Rows.Paired

