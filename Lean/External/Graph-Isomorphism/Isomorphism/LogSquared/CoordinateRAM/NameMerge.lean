module

public import Isomorphism.LogSquared.CoordinateRAM.PointNameScan
public import GIMachine.First.Listed.Merge.Word
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply
public import GIMachine.First.Restrict.Compress

@[expose] public section

/-! # Read a counted list of answers and compress its union in a faithful representation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

theorem rowMerge {G X : α → Type} [∀ b, Group (G b)] {m : α → ℕ}
    (u : ∀ b, G b →* Perm (m b))
    (raw : ∀ b (zs : List (Option (GI.GeneratorCoset (G b)))),
      Listed.Merge.raw (m b) (Codec.nat.put zs.length ++ zs.flatMap (Solvable.reply (u b))) =
        Solvable.reply (u b) (GI.GeneratorCoset.merge zs))
    (l : ∀ b, List (X b)) (z : ∀ b, X b → Option (GI.GeneratorCoset (G b)))
    (hm : Num Γ m) (hn : Num Γ (fun b => (l b).length))
    (items : Word (Γ.bindFin fun b => (l b).length) (fun w =>
      Solvable.reply (u w.1) (z w.1 ((l w.1).get w.2)))) :
    Word Γ (fun b => Solvable.reply (u b) (GI.GeneratorCoset.merge ((l b).map (z b)))) := by
  have rows := Restrict.flatMap_word (l := l) (f := fun b x => Solvable.reply (u b) (z b x))
    hn items
  let stream := fun b => Codec.nat.put (l b).length ++
    (l b).flatMap (fun x => Solvable.reply (u b) (z b x))
  have recorded : Word Γ stream := hn.put.append rows
  apply recorded.letWord
  apply (Listed.Merge.raw_word (hm.ones.pull id some (fun _ _ => rfl))
    (Word.input (Γ.adjoin stream) none)).congr
  intro b
  have eq := raw b ((l b).map (z b))
  rw [List.length_map,List.flatMap_map] at eq
  exact eq


open GI.Position.Batches
variable {G X : α → Type} [∀ i, Group (G i)] [∀ i, DecidableEq (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {n : α → ℕ}

theorem keepReply (u : ∀ i, G i →* Perm (n i)) (hu : ∀ i, Function.Injective (u i))
    (ρ : ∀ i, RightAction (G i) (X i)) (hρ : ∀ i, Function.Injective (ρ i).toPerm)
    (l : ∀ i, List (X i)) (hl : ∀ i x, x ∈ l i)
    (z : ∀ i, Option (GeneratorCoset (G i)))
    (hn : Num Γ n) (v : Word Γ (fun i => Solvable.reply (u i) (z i))) :
    Word Γ (fun i => Solvable.reply (u i) (retain (ρ i) (l i) (z i))) := by
  apply (Restrict.compact_word hn (r := fun i => (z i).map (GeneratorCoset.project (u i))) v).congr
  intro i
  cases z i with
  | none => rfl
  | some b =>
    change (Payload.cosetCodec _).option.put
      (some ⟨compressGenerators (b.generators.map (u i)),u i b.rep⟩) =
      (Payload.cosetCodec _).option.put (some
        ⟨(compressWith (Sift.fastMember (ρ i) (l i)) b.generators).map (u i),u i b.rep⟩)
    exact congrArg (fun r => (Payload.cosetCodec _).option.put (some ⟨r,u i b.rep⟩))
      (Window.compress_map (u i) (hu i) (Sift.fastMember_correct (ρ i) (hρ i) (l i) (hl i))
        groupMember_spec b.generators)

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
