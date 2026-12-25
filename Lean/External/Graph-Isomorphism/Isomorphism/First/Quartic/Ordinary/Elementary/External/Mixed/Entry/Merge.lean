module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Entry.Routes
public import GIMachine.First.Listed.Merge.Word

@[expose] public section

/-!
# Combining the branch transporters without changing their order
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open GI.RAM.Quartic GI.FiniteAlgebra Module MulOpposite

open ShortRead GI.Faithful

namespace Batch

variable (b : Batch) (j : b.x.I)

theorem merged : Listed.Merge.raw b.x.a.width (Codec.nat.put (b.replies j).length ++
    (b.replies j).flatMap (Pullback.reply b.x.act)) =
    Pullback.reply b.x.act (b.result j) := by
  let hf := EqualizerRAM.actual_faithful b.x.N.R b.x.B.v
  let R : Numbered b.x.a.width b.x.a.width b.x.N.L :=
    { action := b.x.act
      injective := hf
      gens := b.x.N.R.actual
      generated := b.x.N.R.actual_top
      classBound := GammaHat.of_injective b.x.act hf (GammaHat.perm (by simp)) }
  have h := Listed.Merge.raw_eq R (b.replies j)
  rw [Listed.Merge.stream_eq] at h
  rw [b.combined j]
  exact h

end Batch

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {b : α → Batch}

namespace Surface

variable (h : Surface Γ b)
include h

variable (hf : ∀ i, Span.Faithful (b i).x) (j : ∀ i, (b i).x.I)
    (u : Shown Γ (fun i => board (b i).x.a) (fun i => (b i).roll.atRow (j i)))
include hf u


theorem result (op : UnitRAM.Serves) (budget : Budget) (join : Joined)
    (d : Archive.Records Γ Local.Task.reply (fun i => (b i).x.a.calls (b i).i (j i))) :
    Word Γ (fun i => Pullback.reply (b i).x.act ((b i).result (j i))) := by
  let l := fun i => (b i).branches (j i)
  have n := (h.branches j u).count
  have w := Restrict.flatMap_word (l := l)
    (f := fun i q => ((b i).route (j i) q).output) n (h.resolve hf j u op budget join d)
  have stream : Word Γ (fun i => Codec.nat.put ((b i).replies (j i)).length ++
      ((b i).replies (j i)).flatMap (Pullback.reply (b i).x.act)) := by
    apply (n.put.append w).congr
    intro i
    simp only [Batch.replies,l,List.length_map,List.flatMap_map]
  exact (Listed.Merge.raw_word h.visible.total stream).congr fun i => (b i).merged (j i)

end Surface

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

