module

public import Isomorphism.Quartic.Affine.Merged.Pick
public import GIMachine.Quartic.Affine.Merged.Images
public import Isomorphism.First.Alternative.Short.Pullback.Finish

@[expose] public section

/-!
# Pulling an ordered answer through a letter cover

The source coset has the subgroup generators and identity
representative.  The action on its image has the same generator order.
A negative reply contributes a single absence tag.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Merged

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic

open GI.RAM.ShortRead

private theorem identity {α : Type} {Γ : Context α} {n : α → ℕ}
    {G : α → Type} [∀ a, Group (G a)] (u : ∀ a, G a →* Perm (n a))
    (l : ∀ a, List (G a)) (hn : Num Γ n) (hl : PermList Γ (fun a => (l a).map (u a))) :
    Word Γ (fun a => Pullback.coset (u a) ⟨l a,1⟩) := by
  apply (Word.append hl (Scan.Table.identity hn)).congr
  intro a
  simp only [Pullback.coset,Payload.cosetCodec,Codec.pair,Codec.via,GeneratorCoset.project,
    map_one]

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {C : ∀ a, (M a).LetterCover} {b : α → ℕ}

theorem lift (view : ∀ a, Descent.View (M a) (u a))
    (hc : Principal.Covered Γ u C) (hm : Num Γ m)
    (z : ∀ a, Option (GeneratorCoset (C a).letters.Product))
    (hz : Word Γ (fun a => Solvable.reply (letters (C a)) (z a))) :
    Word Γ (fun a => Solvable.reply ((u a).comp (C a).H.subtype)
      ((C a).lifts.pullAnswer 1 (z a))) := by
  let t := fun a => (u a).comp (C a).H.subtype
  let q := fun a => letters (C a)
  let e := fun a => (C a).project
  let l := fun a => members (C a)
  let p := fun a => (⟨l a,1⟩ : GeneratorCoset (C a).H)
  let c := fun a => (z a).getD ⟨[],1⟩
  have hp := identity t l hm (source hc)
  have hq := identity (fun a => (q a).comp (e a)) l hc.count (target hc)
  have ht := Pullback.pull t q
    (fun a => (view a).faithful.comp (C a).H.subtype_injective)
    (fun a => faithful (C a)) e p c hm hc.count hp hq (Pullback.content q z hc.count hz)
  have hy : Word Γ (fun a => Pullback.coset (t a) ((C a).lifts.pull 1 (c a))) := by
    apply ht.congr
    intro a
    exact congrArg
      (fun r : Lifts (C a).project (listGroup (members (C a))) =>
        Pullback.coset (t a) (r.pull 1 (c a))) (lifts_eq (C a) (view a))
  apply (hz.iteTop ((Word.bit Γ true).append hy) (Word.bit Γ false)).congr
  intro a
  dsimp only [c,t]
  cases z a <;> rfl

end GI.RAM.First.Quartic.Inflation.Affine.Merged
