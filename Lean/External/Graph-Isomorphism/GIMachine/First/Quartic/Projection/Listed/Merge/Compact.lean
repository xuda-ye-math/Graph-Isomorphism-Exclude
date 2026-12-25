module

public import GIMachine.First.Quartic.Projection.Listed.Model
public import GIMachine.First.Restrict.Job

@[expose] public section

/-!
# Compacting a pair in the source action

Sifting in the paired anchor action and in the two numbered copies of
the source gives the same membership decision. Consequently the
complete list of retained generator occurrences agrees in order.
-/

namespace GI.RAM.QuarticProjection.Listed.Merge

open Formula GI.Position GI.Faithful

theorem compact_eq (M : Model) (z : Option M.Pair) :
    First.Restrict.compactBits (z.map (GeneratorCoset.project M.action)) =
    M.answer (M.shorten z) := by
  cases z with
  | none => rfl
  | some p =>
    change (Payload.cosetCodec (M.n + M.n)).option.put
      (some ⟨compressGenerators (p.generators.map M.action), M.action p.rep⟩) =
      (Payload.cosetCodec (M.n + M.n)).option.put (some
        ⟨(compressWith (Equalizer.member M.R) p.generators).map M.action, M.action p.rep⟩)
    exact congrArg (fun l => (Payload.cosetCodec (M.n + M.n)).option.put
      (some ⟨l,M.action p.rep⟩)) (Window.compress_map M.action
        (Wreath.square_injective M.u M.inj) (Equalizer.member_spec M.R)
        groupMember_spec p.generators)

variable {α : Type} {Γ : Context α} (M : α → Model)

theorem shorten (z : ∀ a, Option (M a).Pair)
    (hn : Num Γ (fun a => (M a).n))
    (hz : Word Γ (fun a => (M a).answer (z a))) :
    Word Γ (fun a => (M a).answer ((M a).shorten (z a))) :=
  (First.Restrict.compact_word (hn.add hn) (r := fun a =>
    (z a).map (GeneratorCoset.project (M a).action)) hz).congr (fun a => compact_eq (M a) (z a))

theorem compact (p : ∀ a, (M a).Pair)
    (hn : Num Γ (fun a => (M a).n))
    (hp : Word Γ (fun a => (M a).coset (p a))) :
    Word Γ (fun a => (M a).coset ((M a).compact (p a))) :=
  (shorten M (fun a => some (p a)) hn ((Word.bit Γ true).append hp)).drop (Num.const Γ 1)

end GI.RAM.QuarticProjection.Listed.Merge
