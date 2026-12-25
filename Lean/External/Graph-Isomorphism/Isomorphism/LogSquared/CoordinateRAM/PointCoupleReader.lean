module

public import Isomorphism.LogSquared.CoordinateRAM.PointCoupleProject

@[expose] public section

/-! # Section replies from the proposed ambient cosets of the reached packets -/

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
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
attribute [local instance] pointType ambientEq
variable [∀ i, Fintype (x i).I]
    {F V : α → Type} [∀ i, Field (F i)] [∀ i, AddCommGroup (V i)] [∀ i, Module (F i) (V i)]
    (M : ∀ i, LineModel (x i).A (F i) (V i)) {r : α → ℕ}
    (l : ∀ i, LinearLayout (x i).A (x i).w (x i).u (r i) (x i).p)
    (v z : ∀ i, V i)
    (src : ∀ i, Source (x i).D (M i) (l i) (x i).s (v i) (z i))
    (t : ∀ i, (x i).upper)


open GI.RAM.ShortRead

def Proposes (Γ : Formula.Context α) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ k j : ∀ i, (x (e i)).ShortRow (r (e i)),
      LightMask Δ (fun i => x (e i)) (fun i => (k i).val) →
      LightMask Δ (fun i => x (e i)) (fun i => (j i).val) →
      ∀ {δ : Type} {Θ : Formula.Context δ} {f : δ → β}, Inclusion Δ Θ f →
      ∀ q : ∀ i, GeneratorCoset (x (e (f i))).fixedGroup,
        (∀ i, q i ∈ ((x (e (f i))).cutRow (l (e (f i))) (k (f i))).branches (j (f i))) →
        Word Θ (fun i => Pullback.coset (x (e (f i))).stabilizerAction (q i)) →
        Word Θ (fun i => Solvable.reply (x (e (f i))).fullAction
          ((x (e (f i))).proposal (M (e (f i))) (l (e (f i))) (v (e (f i))) (z (e (f i)))
            (src (e (f i))) (t (e (f i))) (k (f i)) (j (f i)) (q i)))

set_option maxHeartbeats 700000 in
theorem sectionsOfProposals (h : Lengths Γ x) (cap : JobTape.HasRoom Γ x)
    (read : Proposes M l v z src t Γ) : SectionReader M l v z src t Γ := by
  intro β Δ e inc k j hk hj δ Θ f step q reached hq
  have u := read inc k j hk hj step q reached hq
  obtain ⟨m,hm,hb⟩ := cap
  have a := ((h.pull inc).pull step).finish (fun i => l (e (f i)))
    ⟨_,(hm.weaken inc).weaken step,fun i => hb (e (f i))⟩ (fun i => k (f i)) q
    (fun i => (x (e (f i))).proposal (M (e (f i))) (l (e (f i))) (v (e (f i))) (z (e (f i)))
      (src (e (f i))) (t (e (f i))) (k (f i)) (j (f i)) (q i)) hq u
  exact a.congr fun i => congrArg (Solvable.reply (x (e (f i))).stabilizerAction)
    ((x (e (f i))).section_eq (M (e (f i))) (l (e (f i))) (v (e (f i))) (z (e (f i)))
      (src (e (f i))) (t (e (f i))) (k (f i)) (j (f i)) (q i)).symm

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
