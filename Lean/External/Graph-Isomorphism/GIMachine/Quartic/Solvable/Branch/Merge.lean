module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Frame
public import GIMachine.First.Quartic.LabelCells.Unframe
public import GIMachine.First.Listed.Merge.Word

@[expose] public section

/-!
# Merging all the ordered coset replies

A frame's faithful action and its original generators instantiate the
numbered merger. This step keeps the uncompressed generator list,
including every translated representative in its original position.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Branch

open Formula GI.Faithful LabelStack

theorem raw_eq (F : Frame) (zs : List (Option (GeneratorCoset F.N.G))) :
    Listed.Merge.raw F.n (Codec.nat.put zs.length ++ zs.flatMap (reply F.act)) =
      reply F.act (GeneratorCoset.merge zs) := by
  let R : Numbered F.n F.n F.N.G :=
    { action := F.act
      injective := F.faithful
      gens := F.N.gens
      generated := F.N.generated
      classBound := GammaHat.of_injective F.act F.faithful (GammaHat.perm (by simp)) }
  have h := Listed.Merge.raw_eq R zs
  rw [Listed.Merge.stream_eq] at h
  exact h

variable {α : Type} {Γ : Context α} {F : α → Frame}

theorem merge (zs : ∀ a, List (Option (GeneratorCoset (F a).N.G)))
    (hn : Num Γ (fun a => (F a).n))
    (hz : Word Γ (fun a => frames (reply (F a).act) (zs a))) :
    Word Γ (fun a => reply (F a).act (GeneratorCoset.merge (zs a))) :=
  (Listed.Merge.raw_word hn
    (LabelCells.frames_join (w := fun a => reply (F a).act) (l := zs) hz)).congr
      (fun a => raw_eq (F a) (zs a))

variable {I : α → Type} {l : ∀ a, List (I a)} {w : ∀ a, I a → Bits}

theorem entry (h : Word Γ (fun a => frames (w a) (l a))) :
    Word (Γ.bindFin (fun a => (l a).length)) (fun z => w z.1 ((l z.1).get z.2)) := by
  let k := fun a => (l a).length
  choose tail ht using fun z : Σ a, Fin (k a) => LabelCells.frame_at (w z.1) (l z.1) z.2
  exact (Labels.readPair ((Restriction.skip_many (h.liftFin k) (Num.finIndex Γ k)).congr ht)).1

theorem frames_map (z : ∀ a, I a → Option (GeneratorCoset (F a).N.G))
    (hn : Num Γ (fun a => (l a).length))
    (hz : Word (Γ.bindFin (fun a => (l a).length))
      (fun t => reply (F t.1).act (z t.1 ((l t.1).get t.2)))) :
    Word Γ (fun a => frames (reply (F a).act) ((l a).map (z a))) := by
  apply (Restrict.flatMap_word (l := l)
    (f := fun a i => Driver.frame (reply (F a).act (z a i))) hn (Listed.Pack.frame_word hz)).congr
  intro a
  rw [frames,List.flatMap_map]

end GI.RAM.First.Quartic.Inflation.Solvable.Branch
