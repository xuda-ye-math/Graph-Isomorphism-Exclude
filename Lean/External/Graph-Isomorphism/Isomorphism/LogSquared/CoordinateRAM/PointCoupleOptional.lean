module

public import Isomorphism.LogSquared.CoordinateRAM.PointCouplePull

@[expose] public section

/-! # Retain the singleton merge even when there is only one possible candidate -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}

open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches GI.Vector.Coordinates
open GI.RAM.ShortRead
attribute [local instance] pointType ambientEq
variable (a : PointBoard) [Fintype a.I] {r : ℕ}
    (l : LinearLayout a.A a.w a.u r a.p) (q : GeneratorCoset a.fixedGroup)

def finishMeet (w : Option (GeneratorCoset a.D.lifted.ambient)) :=
  GeneratorCoset.merge [w.bind (a.meetBack l q)]

theorem join_one (w : Option (GeneratorCoset a.D.lifted.ambient)) :
    (Coupling.join a.embedFixed (a.undoFixed l) q w.toList).run (onAmbient a.D l a.s) =
      a.finishMeet l q w := by
  rw [Coupling.join,Query.run_bind,Query.collectAt_run,Query.run,List.map_map]
  cases w <;> rfl

open GI.RAM.QuarticProjection

variable [∀ i, Fintype (x i).I] {m : α → ℕ}
    (L : ∀ i, LinearLayout (x i).A (x i).w (x i).u (m i) (x i).p)
    (h : Lengths Γ x) (cap : JobTape.HasRoom Γ x)

include h cap in
theorem Lengths.optionalBack (u : ∀ i, GeneratorCoset (x i).fixedGroup)
    (w : ∀ i, Option (GeneratorCoset (x i).D.lifted.ambient))
    (hu : Word Γ (fun i => Pullback.coset (x i).stabilizerAction (u i)))
    (hw : Word Γ (fun i => Solvable.reply (x i).fullAction (w i))) :
    Word Γ (fun i => Solvable.reply (x i).stabilizerAction
      ((w i).bind ((x i).meetBack (L i) (u i)))) := by
  let U := fun i => (x i).fullAction
  let P := fun i => w i = none
  apply cases_word (P := P) (Solvable.absent U w hw)
  · apply (Word.bit _ false).congr
    intro i
    rw [show w i.val = none from i.property]
    rfl
  let e := @Subtype.val α (fun i => ¬P i)
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  choose c hc using fun i : {i // ¬P i} => Option.ne_none_iff_exists'.mp i.property
  have t : Word (Γ.reindex e) (fun i => Pullback.coset (U (e i)) (c i)) := by
    apply ((Pullback.content U w h.total hw).reindex e).congr
    intro i
    exact congrArg (Pullback.coset (U (e i))) (by rw [hc i]; rfl)
  obtain ⟨n,hn,hb⟩ := cap
  apply ((h.pull inc).intersectBack (fun i => L (e i)) ⟨_,hn.weaken inc,fun i => hb (e i)⟩
    (fun i => u (e i)) c (hu.weaken inc) t).congr
  intro i
  exact congrArg (Solvable.reply (x (e i)).stabilizerAction)
    (by rw [hc i]; rfl)

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
