module

public import GIMachine.Quartic.Aligned.Common.View
public import GIMachine.First.Image.Conditional
public import GIMachine.First.Restrict.Read
public import GIMachine.First.Seed.Projection

@[expose] public section

/-!
# Answer words for a faithful permutation action

A response begins with a bit indicating whether the solution is present.
On success, the counted generator list precedes its representative.
A single unary field suffices to distinguish the two alternatives.
-/

namespace GI.RAM.Quartic.Aligned.Common

open Formula First First.Image GI.Faithful GI.Tables

def response {G : Type} [Group G] {m : ℕ} (ρ : G →* Perm m) (w : Answer G) : Bits :=
  (Payload.cosetCodec m).option.put (w.map (GeneratorCoset.project ρ))

@[simp] theorem response_none {G : Type} [Group G] {m : ℕ} (ρ : G →* Perm m) :
    response ρ none = [false] := rfl

theorem response_some {G : Type} [Group G] {m : ℕ} (ρ : G →* Perm m)
    (g : GeneratorCoset G) :
    response ρ (some g) = true :: ((Codec.permutation m).list.put (g.generators.map ρ) ++
      (Codec.permutation m).put (ρ g.rep)) := rfl

theorem response_test {G : Type} [Group G] {m : ℕ} (ρ : G →* Perm m)
    (w : Answer G) : field (response ρ w) 0 = 0 ↔ w = none := by
  cases w with
  | none => exact iff_of_true rfl rfl
  | some g =>
    let l := g.generators.map ρ
    change field (true :: ((Codec.nat.put l.length ++ l.flatMap (Codec.permutation m).put)
      ++ (Codec.permutation m).put (ρ g.rep))) 0 = 0 ↔ _
    rw [List.append_assoc,← List.cons_append,
      show true :: Codec.nat.put l.length = Codec.nat.put (l.length + 1) by
        simp [Codec.nat,Codec.unary,List.replicate_succ],field_zero]
    simp

theorem after_generators {m : ℕ} (l : List (Perm m)) (w : Bits) :
    afterFields ((Codec.permutation m).list.put l ++ w)
      ((m+1)*field ((Codec.permutation m).list.put l ++ w) 0+1) = w := by
  change afterFields ((Codec.nat.put l.length ++ l.flatMap (Codec.permutation m).put) ++ w)
    ((m+1)*field ((Codec.nat.put l.length ++ l.flatMap (Codec.permutation m).put) ++ w) 0+1) = w
  rw [List.append_assoc,field_zero,Restrict.after_succ]
  exact Restrict.after_perms l w 0

variable {α : Type} {Γ : Context α} {m : α → ℕ} {G : α → Type} [∀ a, Group (G a)]
    {ρ : ∀ a, G a →* Perm (m a)} {g : ∀ a, GeneratorCoset (G a)}

theorem split_list (l : ∀ a, List (Perm (m a))) (w : α → Bits) (hm : Num Γ m)
    (h : Word Γ (fun a => (Codec.permutation (m a)).list.put (l a) ++ w a)) :
    PermList Γ l ∧ Word Γ w := by
  have skip := ((hm.add (Num.const _ 1)).mul h.headField).add (Num.const _ 1)
  have tail : Word Γ w := (h.afterFields skip).congr fun _ => after_generators _ _
  exact ⟨(Restrict.before_word h tail).congr (fun _ => Restrict.before_append _ _),tail⟩

theorem read_some (hm : Num Γ m)
    (h : Word Γ (fun a => response (ρ a) (some (g a)))) :
    PermList Γ (fun a => (g a).generators.map (ρ a)) ∧
    Scan.Table Γ (fun a => ρ a (g a).rep) :=
  split_list _ _ hm (h.drop (Num.const _ 1))

theorem write_some (hl : PermList Γ (fun a => (g a).generators.map (ρ a)))
    (ht : Scan.Table Γ (fun a => ρ a (g a).rep)) :
    Word Γ (fun a => response (ρ a) (some (g a))) :=
  (Word.const _ [true]).append (Word.append hl ht)

theorem response_empty {w : ∀ a, Answer (G a)}
    (h : Word Γ (fun a => response (ρ a) (w a))) :
    Num Γ (fun a => Image.bit (w a = none)) :=
  (bit_isZero h.headField).congr fun a =>
    congrArg Image.bit (propext (response_test (ρ a) (w a)))

end GI.RAM.Quartic.Aligned.Common
