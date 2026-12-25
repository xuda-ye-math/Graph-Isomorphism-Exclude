module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Search.Primitive

@[expose] public section

/-!
# The mixed-node selection formula

The first interface allows any supplied point order. In a recursive
call numbered in the original presentation order, that input is
obtained directly from the point count.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM


theorem numbered_points {α : Type} {Γ : Formula.Context α} {P : α → Type} {b : α → ℕ}
    (v : ∀ i, P i ≃ Fin (b i)) (ps : ∀ i, List (P i)) (hb : Num Γ b)
    (ord : ∀ i, (ps i).map (v i) = List.finRange (b i)) :
    Word Γ (fun i => Codec.nat.list.put ((ps i).map fun y => (v i y).val)) := by
  apply (Word.vector hb (f := fun _ j => j.val) (Num.finIndex Γ b)).congr
  intro i
  change Codec.nat.list.put (List.ofFn (@Fin.val (b i))) = _
  rw [List.ofFn_eq_map,← ord i,List.map_map]
  rfl

open GI.Position.Batches.Mixed (Node)

universe w r s

variable {α : Type} {Γ : Formula.Context α} {G P : α → Type} {ι : α → Type r} {F : α → Type s}
    [∀ i, Group (G i)] [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    [∀ i, Finite (G i)] [∀ i, DecidableEq (G i)] [∀ i, DecidableEq (ι i)] [∀ i, Field (F i)]
    {k b : α → ℕ} (N : ∀ i, Node.{w} (G i) (ι i) (P i) (F i) (k i))
    (v : ∀ i, P i ≃ Fin (b i))
    (h : Exposed Γ (fun i => (N i).R) v)
    (hc : Num Γ (fun i => 2^k i))
    (z : ∀ i, GeneratorCoset (N i).L)
    (hz : Word Γ (fun i => Pullback.coset (actual (N i).R (v i)) (z i)))

include h hc hz

theorem select (ps : Word Γ (fun i => Codec.nat.list.put
      ((N i).R.domain.points.map (fun y => (v i y).val))))
    (ht : ∀ i, 0 < k i) (hd : ∀ i, (N i).degree ≤ 2^k i) :
    PermList Γ (fun i => ((N i).select (ht i) (hd i) (z i)).generators.map
      ((actual (N i).R (v i)).comp (listGroup (z i).generators).subtype)) :=
  select_of_advances N v h hc ps z hz advances ht hd

theorem selectOrdered
    (ord : ∀ i, (N i).R.domain.points.map (v i) = List.finRange (b i))
    (ht : ∀ i, 0 < k i) (hd : ∀ i, (N i).degree ≤ 2^k i) :
    PermList Γ (fun i => ((N i).select (ht i) (hd i) (z i)).generators.map
      ((actual (N i).R (v i)).comp (listGroup (z i).generators).subtype)) :=
  select N v h hc z hz (numbered_points v (fun i => (N i).R.domain.points) h.width ord) ht hd

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

