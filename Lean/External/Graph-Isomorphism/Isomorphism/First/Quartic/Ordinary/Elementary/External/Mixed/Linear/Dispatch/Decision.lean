module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.Next
public import GIMachine.Quartic.Solvable.Selection.Complete

@[expose] public section

/-!
# From the chosen decomposition to the next request

The constructor of the actual selected decision determines the
operand stream. Its cut rows or subgroup generators are read from
that same stream, including the original order of the block family.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow

open Solvable
open Solvable.Control (tag done narrowHeader accepts prepend short result gather)

open Formula Image GI.RAM.Quartic.Aligned.Common

section

variable (X : Job)

def index : X.N.Decision → ℕ
  | .cut _ => 0
  | .commuting .. => 1
  | .blocks .. => 2

theorem index_eq (d : X.N.Decision) : field (X.decision d) 0 = index X d := by
  cases d <;> exact field_zero _ _

theorem at_cut (d : X.N.Decision) (h : index X d = 0) : ∃ C, d = .cut C := by
  cases d with
  | cut C => exact ⟨C,rfl⟩
  | _ => contradiction

theorem at_commuting (d : X.N.Decision) (h : index X d = 1) :
    ∃ s hi ha, d = .commuting s hi ha := by
  cases d with
  | commuting s hi ha => exact ⟨s,hi,ha,rfl⟩
  | _ => simp only [index] at h; omega

theorem at_blocks (d : X.N.Decision) (h₀ : index X d ≠ 0) (h₁ : index X d ≠ 1) :
    ∃ s m hm hi B, d = .blocks s m hm hi B := by
  cases d with
  | blocks s m hm hi B => exact ⟨s,m,hm,hi,B,rfl⟩
  | cut => exact False.elim (h₀ rfl)
  | commuting => exact False.elim (h₁ rfl)

theorem at_base (d : X.N.SimpleChoice) (h : (X.simple d).length = 1) :
    ∃ s, d = .base s := by
  cases d with
  | base s => exact ⟨s,rfl⟩
  | cut C =>
    have hx : (X.rows C.rows).length ≠ 0 := by
      simp only [Frame.rows,GI.RAM.Quartic.Elimination.rows,Codec.list,List.length_append,
        Codec.nat_length]
      omega
    exact False.elim (hx (Nat.succ.inj h))

theorem at_split (d : X.N.SimpleChoice) (h : (X.simple d).length ≠ 1) :
    ∃ C, d = .cut C := by
  cases d with
  | base => exact False.elim (h rfl)
  | cut C => exact ⟨C,rfl⟩

end

variable {α : Type} {Γ : Context α} {X : α → Job} (h : Input Γ X)

include h

theorem simple_word (d : ∀ a, (X a).N.SimpleChoice)
    (hd : Word Γ (fun a => (X a).simple (d a))) :
    Word Γ (fun a => simple (X a) (d a)) := by
  apply cases_word (LabelScheme.bit_eq_num hd.length (Num.const Γ 1))
  · apply (((Num.const Γ 4).put.append h.packet).reindex Subtype.val).congr
    intro a
    obtain ⟨s,he⟩ := at_base (X a.val) (d a.val) a.property
    rw [he]
    rfl
  · let e := @Subtype.val α (fun a => ((X a).simple (d a)).length ≠ 1)
    choose C he using fun b => at_split (X (e b)) (d (e b)) b.property
    have hc : Word (Γ.reindex e) (fun b => (X (e b)).rows (C b).rows) := by
      apply ((hd.reindex e).drop (Num.const _ 1)).congr
      intro b
      dsimp only [Function.comp_apply]
      rw [he]
      rfl
    apply (split_word (h.reindex e) C hc 2 (Num.const _ 2).put).congr
    intro b
    rw [show d b.val = _ from he b]
    rfl

theorem blocks_word (s : ∀ a, List (X a).N.G) (m : α → ℕ)
    (hm : ∀ a, 2 ≤ m a) (hi : ∀ a, (listGroup (s a)).index ≤ m a ^ 14)
    (B : ∀ a, ((X a).N.restrict (s a)).Family ((X a).N.dimension / m a))
    (hd : Word Γ (fun a => (X a).decision (.blocks (s a) (m a) (hm a) (hi a) (B a)))) :
    Word Γ (fun a => select (X a) (.blocks (s a) (m a) (hm a) (hi a) (B a))) := by
  have packet : Word Γ (fun a => Driver.frame ((X a).groupWord (s a)) ++
      (Codec.nat.put (m a) ++ (X a).blocks (B a))) :=
    (hd.afterFields (Num.const _ 1)).congr fun _ => Restrict.after_one _ _
  obtain ⟨hs,rest⟩ := Fields.split packet
  have mt : Num Γ m := rest.headField.congr fun _ => field_zero _ _
  have hb : Word Γ (fun a => (X a).blocks (B a)) :=
    (rest.afterFields (Num.const _ 1)).congr fun _ => Restrict.after_one _ _
  have hk := Atom.Prime.divide h.toData.dimension mt
  exact begin_word h s hs _ (Selection.power mt 14) hi
    ((Num.const Γ 3).put.append (hk.put.append (Fields.frame_word hb)))

theorem select_word (d : ∀ a, (X a).N.Decision)
    (hd : Word Γ (fun a => (X a).decision (d a))) :
    Word Γ (fun a => select (X a) (d a)) := by
  have hi : Num Γ (fun a => index (X a) (d a)) :=
    hd.headField.congr fun a => index_eq (X a) (d a)
  apply cases_word (bit_isZero hi)
  · let e := @Subtype.val α (fun a => index (X a) (d a) = 0)
    choose C he using fun b => at_cut (X (e b)) (d (e b)) b.property
    have hc : Word (Γ.reindex e) (fun b => (X (e b)).rows (C b).rows) := by
      apply ((hd.reindex e).afterFields (Num.const _ 1)).congr
      intro b
      dsimp only [Function.comp_apply]
      rw [he]
      exact Restrict.after_one _ _
    apply (split_word (h.reindex e) C hc 1 (Num.const _ 1).put).congr
    intro b
    rw [show d b.val = _ from he b]
    rfl
  · let u := @Subtype.val α (fun a => index (X a) (d a) ≠ 0)
    apply cases_word (LabelScheme.bit_eq_num (hi.reindex u) (Num.const _ 1))
    · let e := fun b : {b // index (X (u b)) (d (u b)) = 1} => u b.val
      choose s ht ha he using fun b => at_commuting (X (e b)) (d (e b)) b.property
      have hs : PermList (Γ.reindex e) (fun b => (s b).map (X (e b)).act) := by
        apply ((hd.reindex e).afterFields (Num.const _ 1)).congr
        intro b
        dsimp only [Function.comp_apply]
        rw [he]
        exact Restrict.after_one _ _
      apply (begin_word (h.reindex e) s hs _ (Selection.power (h.toData.dimension.reindex e) 29)
        ht (Num.const _ 2).put).congr
      intro b
      rw [show d b.val.val = _ from he b]
      rfl
    · let e := fun b : {b // index (X (u b)) (d (u b)) ≠ 1} => u b.val
      choose s m hm ht B he using fun b => at_blocks (X (e b)) (d (e b)) b.val.property b.property
      have hw := (hd.reindex e).congr (fun b => congrArg (X (e b)).decision (he b))
      apply (blocks_word (h.reindex e) s m hm ht B hw).congr
      intro b
      rw [show d b.val.val = _ from he b]

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow

