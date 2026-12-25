module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixStep

@[expose] public section

/-! # Realize the entire list of prefix intersections by bounded iteration -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead GI.RAM.QuarticProjection
open GI.Position.Batches.Coupling GI.Tables.Subset
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

namespace PrefixRead

variable {T : α → Type} [∀ i, Group (T i)] {n : α → ℕ}
    {U : ∀ i, T i →* Perm (n i)} {F : ∀ i, ∀ p : Pair (T i), p.Reply}

open GI.Position.Batches

theorem Service.chain (h : Service Γ U F)
    (a : ∀ i, Tables.Subset.Result (T i)) (l : ∀ i, List (Tables.Subset.Result (T i)))
    (init : Word Γ (fun i => Solvable.reply (U i) (a i)))
    (count : Num Γ (fun i => (l i).length))
    (items : Word (Γ.bindFin (fun i => (l i).length))
      (fun z => Solvable.reply (U z.1) ((l z.1).get z.2))) :
    Word Γ (fun i => Solvable.reply (U i) ((Coupling.combine (a i) (l i)).run (F i))) := by
  let N := fun i => (l i).length
  let state := fun i j => (Coupling.combine (a i) ((l i).take j)).run (F i)
  let v := fun i j => Solvable.reply (U i) (state i j)
  let Δ := (Γ.bindFin N).adjoin (fun z => v z.1 z.2.val)
  have e : Inclusion Γ Δ Sigma.fst := ⟨some ∘ some,fun _ _ => rfl⟩
  have q : Inclusion (Γ.bindFin N) Δ id := ⟨some,fun _ _ => rfl⟩
  have next : Word Δ (fun z => v z.1 (z.2.val+1)) := by
    apply ((h.pull e).step (fun z => state z.1 z.2.val)
      (fun z => (l z.1).get z.2) (Word.input Δ none) (items.weaken q)).congr
    intro z
    exact congrArg (Solvable.reply (U z.1)) (advance (F z.1) (a z.1) (l z.1) z.2).symm
  apply (Word.iterateFin (v := v) init count next (init.length.add (reply_width h.width))
    (fun i => small (F i) (a i) (l i) (U i) (h.faithful i))).congr
  intro i
  simp only [v,state,List.take_length]

theorem Service.chainMap (h : Service Γ U F) {X : α → Type}
    (a : ∀ i, Tables.Subset.Result (T i)) (l : ∀ i, List (X i))
    (f : ∀ i, X i → Tables.Subset.Result (T i))
    (init : Word Γ (fun i => Solvable.reply (U i) (a i)))
    (count : Num Γ (fun i => (l i).length))
    (items : Word (Γ.bindFin (fun i => (l i).length))
      (fun z => Solvable.reply (U z.1) (f z.1 ((l z.1).get z.2)))) :
    Word Γ (fun i => Solvable.reply (U i)
      ((Coupling.combine (a i) ((l i).map (f i))).run (F i))) := by
  apply h.chain a _ init (count.congr (fun i => (List.length_map (f := f i) (as := l i)).symm))
  let e := fun z : Σ i, Fin ((l i).map (f i)).length =>
    (⟨z.1,⟨z.2.val,by simpa only [List.length_map] using z.2.isLt⟩⟩ : Σ i, Fin (l i).length)
  apply (items.pull e id (by rintro (_ | k) z <;> rfl)).congr
  intro z
  simp only [e,List.get_eq_getElem,List.getElem_map]

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
