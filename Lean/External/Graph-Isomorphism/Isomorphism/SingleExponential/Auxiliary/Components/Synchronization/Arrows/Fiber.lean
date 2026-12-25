module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Fiber
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Tree.Root
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Numbering
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Budget

@[expose] public section

/-!
# The ordered child inclusion and the restricted permutation table

Filtering the displayed projection gives a list of row numbers.
A lookup in this list suffices both for reading a row and for locating
the image of a row after a movement fixing the parent.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Arrows

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
open GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.Tree
open Formula First First.Image GI.Faithful First.Quartic.LabelScheme
open Ideals Aggregate

variable {α β : Type} {Γ : Context α} {Δ : Context β}

private theorem indexWord {n m : α → ℕ} {f : ∀ i, Fin (n i) → Fin (m i)} (hn : Num Γ n)
    (a : ProjMap Γ f) (j : ∀ i, Fin (m i)) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => Codec.nat.list.put (((List.finRange (n i)).filter
      (fun z => decide (f i z = j i))).map Fin.val)) := by
  apply Numbering.filtered _ hn
  have h := a.eval (e := Sigma.fst) (Θ := Γ.bindFin n)
    ⟨some, fun _ _ => rfl⟩ Sigma.snd (Num.finIndex Γ n)
  exact (bit_eq_num h (hj.liftFin n)).congr fun z =>
    congrArg bit (propext (by simp only [decide_eq_true_eq, Fin.val_inj]))

variable {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    [∀ i, Finite (W i)] {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}

structure FiberRead (Γ : Context α)
    (q : ∀ i, Comparison (p i) (G i) (X i) (W i)) (d : Hand)
    (A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d)
    (c : ∀ i, (vertex (q i).P (q i).R d).Center) (N : ∀ i, Subgroup (G i))
    (k : α → ℕ) (T : ∀ i, Fiber (A i) (c i) (N i) (k i)) : Prop where
  count : Num Γ k
  row : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, Fin (k (e i)), Num Δ (fun i => (j i).val) →
      Num Δ (fun i => ((T (e i)).z (j i)).val)
  action : CoverRAM.Action Γ (fun i => (q i).u.comp (N i).subtype) (fun i => (T i).action)

namespace FiberRead

variable {c : ∀ i, (vertex (q i).P (q i).R d).Center}
    {N : ∀ i, Subgroup (G i)} {k : α → ℕ}

theorem ofIndices (T : ∀ i, Fiber (A i) (c i) (N i) (k i)) (u : Listed Γ q d A)
    (inj : ∀ i, Function.Injective (T i).z)
    (w : Word Γ (fun i => Numbering.indices (T i).z)) :
    FiberRead Γ q d A c N k T := by
  have sz := Numbering.size (fun i => (T i).z) w
  refine ⟨sz, ?_, sz, ?_⟩
  · intro β Δ e inc j hj
    exact Numbering.read (fun i => (T (e i)).z) (w.weaken inc) j hj
  intro β Δ e inc g hg
  have wt := u.action.table inc (fun i => (g i).val) hg
  exact Numbering.restrict (fun i => (T (e i)).z) (w.weaken inc) (fun i => inj (e i))
    (fun i => (A (e i)).action.toPerm (g i).val)
    (fun i => (T (e i)).action.toPerm (g i))
    (fun i j => (T (e i)).move j (g i)⁻¹) wt

variable {T : ∀ i, Fiber (A i) (c i) (N i) (k i)} (t : FiberRead Γ q d A c N k T)
include t

theorem weaken {e : β → α} (a : Inclusion Γ Δ e) :
    FiberRead Δ (fun i => q (e i)) d (fun i => A (e i)) (fun i => c (e i))
      (fun i => N (e i)) (fun i => k (e i)) (fun i => T (e i)) where
  count := t.count.weaken a
  row b := t.row (e := e ∘ _) ⟨b.port ∘ a.port, fun j i =>
    (b.value (a.port j) i).trans (a.value j _)⟩
  action := t.action.weaken a

theorem atRow (j : ∀ i, Fin (k i)) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => ((T i).z (j i)).val) :=
  t.row (e := id) ⟨id, fun _ _ => rfl⟩ j hj

end FiberRead

theorem failedFiber
    (B : ∀ i, Tree.FailedLarge (A i) (q i).gens (Fintype.card (X i)) largeLevelC)
    (j : ∀ i, (B i).deck.Index) (N : ∀ i, Subgroup (G i))
    (h : ∀ i, N i ≤ (B i).deck.action.stabilizer (j i))
    (u : Listed Γ q d (fun i => (B i).child))
    (f : ProjMap Γ (fun i => (B i).proj)) (hj : Num Γ (fun i => (j i).val)) :
    FiberRead Γ q d (fun i => (B i).child) (fun i => Tree.deckCenter (A i) (B i).deck (j i))
      N (fun i => (B i).k) (fun i => (B i).fiber (j i) (N i) (h i)) :=
  FiberRead.ofIndices _ u (fun i => (B i).fiber_inj (j i) (N i) (h i))
    ((indexWord u.action.count f j hj).congr fun i =>
      congrArg Codec.nat.list.put
        (Ordered.encode (B i).level (B i).proj (B i).mem (B i).card (j i)).symm)

variable {C : ℕ}

theorem smallFiber
    (B : ∀ i, Tree.SmallRoot (A i) (Fintype.card (X i)) C)
    (j : ∀ i, (B i).deck.Index) (N : ∀ i, Subgroup (G i))
    (h : ∀ i, N i ≤ (B i).deck.action.stabilizer (j i))
    (u : Listed Γ q d (fun i => (B i).child))
    (f : ProjMap Γ (fun i => (B i).proj)) (hj : Num Γ (fun i => (j i).val)) :
    FiberRead Γ q d (fun i => (B i).child) (fun i => Tree.deckCenter (A i) (B i).deck (j i))
      N (fun i => (B i).k) (fun i => (B i).fiber (j i) (N i) (h i)) :=
  FiberRead.ofIndices _ u (fun i => (B i).fiber_inj (j i) (N i) (h i))
    ((indexWord u.action.count f j hj).congr fun i =>
      congrArg Codec.nat.list.put
        (Ordered.encode (B i).level (B i).proj (B i).mem (B i).card (j i)).symm)

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows
