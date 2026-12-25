module

public import Isomorphism.First.Quartic.Ordinary.Layers.Batch.Vector

@[expose] public section

/-!
# Row-major execution

Each row is itself a vector program, so the header of every inner
vector remains on the wire, including when the outer list is empty.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM GI.RAM.Formula GI.RAM.Quartic.Aligned.Common GI.RAM.First.Image

namespace Batch

def Pairs {α : Type} (Γ : Formula.Context α) {n : α → ℕ}
    (l : ∀ i, Fin (n i) → Fin (n i) → Script)
    (a : ∀ i, Fin (n i) → Fin (n i) → Bits) : Prop :=
  ∀ ⦃β : Type⦄ ⦃Δ : Formula.Context β⦄ (f : β → α) (r : Γ.Key → Δ.Key),
    (∀ j i, Δ.val (r j) i = Γ.val j (f i)) →
    ∀ u v : ∀ i, Fin (n (f i)), Num Δ (fun i => (u i).val) → Num Δ (fun i => (v i).val) →
    Plays Δ (fun i => l (f i) (u i) (v i)) (fun i => a (f i) (u i) (v i))

theorem row_order {I J : Type} (u : List I) (v : List J) (p : I → J → Script) :
    u.flatMap (fun i => v.flatMap (p i)) =
      (u ×ˢ v).flatMap (fun q => p q.1 q.2) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [List.flatMap_cons,List.product_cons,List.flatMap_append,List.flatMap_map,ih]

theorem packed_codec {m : ℕ} {X : Type} (c : Codec X) (f : Fin m → X) :
    packed (fun i => c.put (f i)) = (c.vector m).put f := by
  change _ = Codec.nat.put (List.ofFn f).length ++ (List.ofFn f).flatMap c.put
  rw [List.length_ofFn,List.ofFn_eq_map,List.flatMap_map]
  rfl

end Batch

theorem Plays.square {α : Type} {Γ : Formula.Context α} {n : α → ℕ}
    {l : ∀ i, Fin (n i) → Fin (n i) → Script}
    {a : ∀ i, Fin (n i) → Fin (n i) → Bits}
    (hn : Num Γ n) (cell : Batch.Pairs Γ l a) :
    Plays Γ (fun i => ((List.finRange (n i)).product (List.finRange (n i))).flatMap
      (fun z => l i z.1 z.2)) (fun i => Batch.packed (fun u => Batch.packed (a i u))) := by
  let row := fun i j => (List.finRange (n i)).flatMap (l i j)
  have rows : Batch.Cells Γ row (fun i j => Batch.packed (a i j)) := by
    intro β Δ f r he u hu
    apply Plays.vector (l := fun i => l (f i) (u i)) (a := fun i => a (f i) (u i))
      (hn.pull f r he)
    intro γ Θ g s hg v hv
    exact cell (f ∘ g) (s ∘ r) (fun _ _ => (hg _ _).trans (he _ _))
      (fun i => u (g i)) v (hu.pull g s hg) hv
  exact (Plays.vector hn rows).congr (fun i => Batch.row_order _ _ (l i)) (fun _ => rfl)

end GI.Quartic.OrdinaryRAM.Regular.Layers

