module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Local.Accounting

@[expose] public section

/-!
# A polynomial bound on each actual permutation-coset reply
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

open Formula Image GI.Faithful GI.RAM.ShortRead
open GI.Position GI.Position.Batches.Mixed GI.Primitive Module

open GI.Position.BudgetTest

def replyWidth (d : ℕ) := 1 + (d*d + 1 + d*d*Payload.permBound d + Payload.permBound d)

theorem short_size {L : Type} [Group L] [Finite L] {n d : ℕ}
    (u : L →* Perm n) (hu : Function.Injective u)
    (a : Option (GeneratorCoset L)) (ha : Short a) (hn : n ≤ d) :
    (Pullback.reply u a).length ≤ replyWidth d := by
  cases a with
  | none => exact Nat.le_add_right 1 _
  | some x =>
    have hg : x.generators.length ≤ d*d := by
      apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
      calc
        _ ≤ Nat.card L := ha x rfl
        _ ≤ Nat.card (Equiv.Perm (Fin n)) := Nat.card_le_card_of_injective u hu
        _ = n.factorial := by rw [Nat.card_perm,Nat.card_fin]
        _ ≤ n^n := Nat.factorial_le_pow _
        _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
        _ = _ := (pow_mul ..).symm
        _ ≤ 2 ^ (d*d) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hn hn)
    have hp : Payload.permBound n ≤ Payload.permBound d := by
      unfold Payload.permBound
      exact Nat.add_le_add (Nat.add_le_add_right hn _) (Nat.mul_le_mul hn (Nat.add_le_add_right hn _))
    have hl := (Codec.permutation n).list_length_le (x.generators.map u) (Payload.permBound n)
      (fun σ _ => Codec.permutation_length_le σ)
    rw [List.length_map] at hl
    change (true :: _).length ≤ _
    rw [List.length_cons,Nat.add_comm]
    change 1 + (((Codec.permutation n).list.put (x.generators.map u)) ++
      ((Codec.permutation n).put (u x.rep))).length ≤ _
    rw [List.length_append]
    exact Nat.add_le_add_left (Nat.add_le_add
      (hl.trans (Nat.add_le_add (Nat.add_le_add_right hg _) (Nat.mul_le_mul hg hp)))
      ((Codec.permutation_length_le (u x.rep)).trans hp)) _

theorem Task.bound (a : Task) {d : ℕ} (h : a.N.degree + a.S.b ≤ d) :
    a.reply.length ≤ replyWidth d :=
  short_size a.act (EqualizerRAM.actual_faithful a.N.R a.S.v) a.plan.answer a.plan.short h

theorem reply_width {α : Type} {Γ : Context α} {d : α → ℕ} (hd : Num Γ d) :
    Num Γ (fun i => replyWidth (d i)) := by
  have one := Num.const Γ 1
  have hp := (hd.add one).add (hd.mul (hd.add one))
  have sq := hd.mul hd
  exact one.add (((sq.add one).add (sq.mul hp)).add hp)
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

