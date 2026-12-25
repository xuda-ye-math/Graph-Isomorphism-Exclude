module

public import Isomorphism.LogSquared.CoordinateRAM.PointReachedGenerators

@[expose] public section

/-! # Request the prefix word only after successful span alignment -/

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
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches GI.Vector.Coordinates Module
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq

open GI.RAM.ShortRead
namespace BranchPlan

variable {r : α → ℕ} [∀ i, Fintype (x i).I] {d : ∀ i, (x i).BranchPlan (r i)}
    (u : ∀ i, Stored (d i)) (l : ∀ i, Reached (d i))

set_option maxHeartbeats 750000 in
theorem Visible.pull {β : Type} {Δ : Formula.Context β} {e : β → α}
    (h : Visible l Γ) (j : Inclusion Γ Δ e) : Visible (fun i => l (e i)) Δ :=
  ⟨Word.weaken h.move j,Word.weaken h.gens j,h.left.pull e j.port j.value,
    h.right.pull e j.port j.value,Word.weaken h.branch j⟩

def ReadSpans (Γ : Formula.Context α) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ p : ∀ i, Reached (d (e i)), Visible p Δ →
      Word Δ (fun i => Solvable.reply (p i).batchAct ((p i).spanAnswer (u (e i))))

def ReadPrefixes (Γ : Formula.Context α) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ p : ∀ i, Reached (d (e i)), Visible p Δ →
    ∀ b : ∀ i, (p i).Hit (u (e i)), Aligned b Δ →
      Word Δ (fun i => Solvable.reply ((p i).pairs (u (e i))) (b i).result)

set_option maxHeartbeats 750000 in
theorem afterSpan (w : Word Γ (fun i => Solvable.reply (l i).batchAct ((l i).spanAnswer (u i))))
    (hit : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ b : ∀ i, (l (e i)).Hit (u (e i)),
        Word Δ (fun i => Solvable.reply ((l (e i)).pairs (u (e i))) (b i).result)) :
    Parts u l Γ := by
  refine ⟨w,?_⟩
  let P := fun i => (l i).spanAnswer (u i) = none
  apply cases_word (P := P) (Solvable.absent (fun i => (l i).batchAct)
    (fun i => (l i).spanAnswer (u i)) w)
  · apply (Word.bit _ false).congr
    intro i
    exact congrArg (Solvable.reply ((l i.val).pairs (u i.val)))
      ((l i.val).miss (u i.val) i.property).symm
  let f := @Subtype.val α (fun i => ¬P i)
  have j : Inclusion Γ (Γ.reindex f) f := ⟨id,fun _ _ => rfl⟩
  choose c hc using fun i : {i // ¬ P i} => Option.ne_none_iff_exists'.mp i.property
  let b : ∀ i, (l (f i)).Hit (u (f i)) := fun i => ⟨c i,hc i⟩
  exact (hit j b).congr fun i =>
    congrArg (Solvable.reply ((l (f i)).pairs (u (f i)))) (b i).answer.symm

set_option maxHeartbeats 750000 in
theorem parts (h : Lengths Γ x) (spans : ReadSpans u Γ)
    (prefixes : ReadPrefixes u Γ) : ReadsParts u Γ := by
  intro β Δ e inc p hp
  have w := spans inc p hp
  apply afterSpan (fun i => u (e i)) p w
  intro δ Θ f j b
  have k : Inclusion Γ Θ (e ∘ f) :=
    ⟨j.port ∘ inc.port,fun z i => (j.value (inc.port z) i).trans (inc.value z (f i))⟩
  have a := aligned (l := fun i => p (f i)) (u := fun i => u (e (f i))) b (h.pull k) (w.weaken j)
  exact prefixes k (fun i => p (f i)) (Visible.pull p hp j) b a

end BranchPlan
end PointBoard
end GI.LogSquared.Wide.Wire.CoordinatePlay
end
