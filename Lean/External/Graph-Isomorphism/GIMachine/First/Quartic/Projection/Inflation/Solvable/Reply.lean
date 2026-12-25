module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Additive.Pull
public import GIMachine.First.Affine.Upper.Split
public import GIReduce.Algebra.Finite.Transport.Result

@[expose] public section

/-!
# Reading, shifting and shortening an affine reply

The default data on an absent branch are the empty list and the
identity. The separate presence bit is always retained. This makes
both correction and the final right shift uniform in the outcome.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable

open Formula Image GI.Faithful GI.FiniteAlgebra.Dispatch

section

variable {G : Type} [Group G]

def generators (r : Option (GeneratorCoset G)) := (r.map GeneratorCoset.generators).getD []

def representative (r : Option (GeneratorCoset G)) := (r.map GeneratorCoset.rep).getD 1

theorem reply_head {n : ℕ} (u : G →* Perm n) (r : Option (GeneratorCoset G)) :
    field (reply u r) 0 = 0 ↔ r = none := by
  cases r with
  | none => exact iff_of_true rfl rfl
  | some b =>
    let s := b.generators.map u
    let t := s.flatMap (Codec.permutation n).put
    let w := (Codec.permutation n).put (u b.rep)
    change field (true :: ((Codec.nat.put s.length ++ t) ++ w)) 0 = 0 ↔ _
    rw [List.append_assoc, wire_unary, ← List.cons_append, ← ones_succ,
      ← wire_unary, field_zero]
    simp

end

variable {α : Type} {Γ : Context α} {n : α → ℕ}
    {G H : α → Type} [∀ a, Group (G a)] [∀ a, Group (H a)]
    (u : ∀ a, G a →* Perm (n a)) (r : ∀ a, Option (GeneratorCoset (G a)))

theorem absent (hr : Word Γ (fun a => reply (u a) (r a))) :
    Num Γ (fun a => bit (r a = none)) :=
  (bit_isZero hr.headField).congr fun a => congrArg bit (propext (reply_head (u a) (r a)))

theorem parts (hn : Num Γ n) (hr : Word Γ (fun a => reply (u a) (r a))) :
    PermList Γ (fun a => (generators (r a)).map (u a)) ∧
      Scan.Table Γ (fun a => u a (representative (r a))) := by
  let l := fun a => (generators (r a)).map (u a)
  let w := fun a => (Codec.permutation (n a)).put (u a (representative (r a)))
  have data : Word Γ (fun a => (Codec.permutation (n a)).list.put (l a) ++ w a) := by
    apply (Word.iteEq (absent u r hr) (Num.const Γ 1)
      (Word.append (PermList.empty n) (Scan.Table.identity hn))
      (hr.drop (Num.const Γ 1))).congr
    intro a
    dsimp only [l,w]
    cases r a with
    | none =>
      rw [ite_eq_left (bit_true rfl)]
      simp only [generators, representative, Option.map_none, Option.getD_none, map_one,
        List.map_nil]
    | some b =>
      rw [ite_eq_right (mt (bit_eq _).mp (Option.some_ne_none b))]
      rfl
  have hw : Word Γ w := (First.Affine.Upper.skip_word hn data).congr
    (fun a => First.Affine.Upper.skips _ (l a) (w a))
  exact ⟨(Restrict.before_word data hw).congr (fun _ => Restrict.before_append _ _), hw⟩

theorem assemble (ha : Num Γ (fun a => bit (r a = none)))
    (hl : PermList Γ (fun a => (generators (r a)).map (u a)))
    (hy : Scan.Table Γ (fun a => u a (representative (r a)))) :
    Word Γ (fun a => reply (u a) (r a)) := by
  apply (Word.iteEq ha (Num.const Γ 1) (Word.bit Γ false)
    ((Word.bit Γ true).append (Word.append hl hy))).congr
  intro a
  dsimp only
  cases r a with
  | none => rw [ite_eq_left (bit_true rfl)]; rfl
  | some b =>
    rw [ite_eq_right (mt (bit_eq _).mp (Option.some_ne_none b))]
    rfl

theorem shift (f : ∀ a, H a →* G a) (x : ∀ a, G a) (z : ∀ a, Option (GeneratorCoset (H a)))
    (hn : Num Γ n) (hx : Scan.Table Γ (fun a => u a (x a)))
    (hz : Word Γ (fun a => reply ((u a).comp (f a)) (z a))) :
    Word Γ (fun a => reply (u a) (Result.shift (f a) (x a) (z a))) := by
  obtain ⟨hs,hy⟩ := parts (fun a => (u a).comp (f a)) z hn hz
  have ht := absent (fun a => (u a).comp (f a)) z hz
  apply (Word.iteEq ht (Num.const Γ 1) (Word.bit Γ false)
    ((Word.bit Γ true).append (Word.append hs (hy.mul hx hn)))).congr
  intro a
  dsimp only
  cases z a with
  | none => rw [ite_eq_left (bit_true rfl)]; rfl
  | some b =>
    rw [ite_eq_right (mt (bit_eq _).mp (Option.some_ne_none b))]
    simp only [reply, Result.shift, Option.map_some, generators, representative, Option.getD_some,
      GeneratorCoset.project, Payload.cosetCodec, Codec.pair, Codec.option, Codec.via,
      List.map_map, MonoidHom.comp_apply, map_mul, Function.comp_def]
    rfl

end GI.RAM.First.Quartic.Inflation.Solvable
