module

public import Isomorphism.LogSquared.SubsetRAM.Kernel
public import GIMachine.First.Listed.Merge.Word
public import GIMachine.First.Restrict.Keep

@[expose] public section

/-!
# Binary intersection and ordered concatenation of successful cosets
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SubsetPlay

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling GI.Tables.Subset
open Formula Image Mixed.Cover GI.RAM.ShortRead GI.Position.Batches
open Mixed.Outer (Axis Data Read Full loop pass replay)

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Task}

theorem concatenate (x : Task) (l : List (Cell x)) :
    Listed.Merge.raw x.width (Codec.nat.put l.length ++ l.flatMap (Pullback.reply x.act)) =
      Pullback.reply x.act (GeneratorCoset.merge l) := by
  let h := x.faithful
  let R : GI.Faithful.Numbered x.width x.width x.G :=
    { action := x.act
      injective := h
      gens := x.gens
      generated := x.top
      classBound := GammaHat.of_injective x.act h (GammaHat.perm (by simp)) }
  have e := Listed.Merge.raw_eq R l
  rw [Listed.Merge.stream_eq] at e
  exact e

namespace Input

variable (h : Input Γ a)
include h

theorem intersect {u v : ∀ i, Cell (a i)} (hu : Returned Γ a u) (hv : Returned Γ a v) :
    Returned Γ a (fun i => (meet (u i) (v i)).run (a i).intersection) := by
  let q := fun i => Coupling.Pair.mk ((u i).getD ⟨[],1⟩) ((v i).getD ⟨[],1⟩)
  have both := h.meetPair (Δ := Γ) (e := id) ⟨id,fun _ _ => rfl⟩ q (Pullback.content (fun i => (a i).act) u h.width hu)
    (Pullback.content (fun i => (a i).act) v h.width hv)
  apply (hu.iteTop (hv.iteTop both (Word.bit _ false)) (Word.bit _ false)).congr
  intro i
  dsimp only [q]
  cases (u i) <;> cases (v i) <;> rfl

theorem collect {X : α → Type} (l : ∀ i, List (X i)) (f : ∀ i, X i → Cell (a i))
    (size : Num Γ (fun i => (l i).length))
    (items : Returned (Γ.bindFin (fun i => (l i).length)) (a ∘ Sigma.fst)
      (fun z => f z.1 ((l z.1).get z.2))) :
    Returned Γ a (fun i => GeneratorCoset.merge ((l i).map (f i))) := by
  have rows := Restrict.flatMap_word (l := l) (f := fun i x => Pullback.reply (a i).act (f i x))
    size items
  apply (Listed.Merge.raw_word h.width (size.put.append rows)).congr
  intro i
  have e := concatenate (a i) ((l i).map (f i))
  rw [List.length_map,List.flatMap_map] at e
  exact e

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SubsetPlay
