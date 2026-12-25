module

public import Isomorphism.First.Quartic.Ordinary.RowControl.Actions
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Split

@[expose] public section

/-!
# Reading a split induced through a quotient

A section is part of the mathematical definition of the split. On
the images of the numbered generators each action equals the one on
the original generator. This avoids a second section computation.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus

open Formula First First.Image GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM.TableLocal GI.Faithful.Ordinary.Table.Local
open Linked.Input.MovingRows

variable {α : Type} {Γ : Context α} {d s a u v : α → ℕ}
    {G H B : α → Type} [∀ b, Group (G b)] [∀ b, Group (H b)]

theorem splitCases {P : α → Prop} (h : Num Γ (fun b => bit (P b)))
    {R : ∀ b, Numbered (d b) (s b) (G b)} {S : ∀ b, Split (R b)}
    (yes : Given (Γ.reindex (@Subtype.val α P))
      (fun b => R b.val) (fun b => S b.val))
    (no : Given (Γ.reindex (@Subtype.val α (fun b => ¬P b)))
      (fun b => R b.val) (fun b => S b.val)) :
    Given Γ R S :=
  ⟨cases_word h yes.topSize.ones no.topSize.ones,
    cases_word h yes.localSize.ones no.localSize.ones,
    cases_word h yes.top no.top,cases_word h yes.small no.small⟩

theorem splitDescend (R : ∀ b, Numbered (d b) (s b) (G b))
    (e : ∀ b, H b →* G b) (pick : ∀ b, G b → H b)
    (he : ∀ b, Function.RightInverse (pick b) (e b))
    (f : ∀ b, H b →* Perm (u b)) (g : ∀ b, H b →* Perm (v b))
    (hk : ∀ b x, e b x = 1 ↔ f b x = 1 ∧ g b x = 1)
    (hu : ∀ b, u b ≤ s b) (hv : ∀ b, v b ≤ s b) (ha : ∀ b, v b ≤ 4*a b)
    (hb : ∀ b, Nat.clog 2 (Nat.card (f b).range) ≤ Nat.clog 2 (Nat.card (B b)))
    (l : ∀ b, List (H b)) (hl : ∀ b, (R b).gens = (l b).map (e b))
    (hnt : Num Γ u) (hnl : Num Γ v)
    (ht : PermList Γ (fun b => (l b).map (f b))) (hs : PermList Γ (fun b => (l b).map (g b))) :
    Given Γ R (fun b =>
      (descend (R b) (e b) (pick b) (he b) (f b) (g b) (hk b) (hu b) (hv b) (ha b) (hb b)).split) := by
  have h (b : α) (x : H b) :=
    descent (R b) (e b) (pick b) (he b) (f b) (g b) (hk b) (hu b) (hv b) (ha b) (hb b) x
  refine ⟨hnt,hnl,?_,?_⟩
  · apply Word.congr ht
    intro b
    apply congrArg (Codec.permutation _).list.put
    simp only [hl,List.map_map]
    exact List.map_congr_left fun x _ => (h b x).1.symm
  apply Word.congr hs
  intro b
  apply congrArg (Codec.permutation _).list.put
  simp only [hl,List.map_map]
  exact List.map_congr_left fun x _ => (h b x).2.symm

end GI.RAM.Quartic.Focus

