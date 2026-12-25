module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Queries
public import GIMachine.Quartic.Affine.Advance.Sum

@[expose] public section

/-!
# Reading a moving label in the stabilizer

Use the ordered sum of the faithful and auxiliary actions when
recovering the image of an arbitrary label. The auxiliary action
itself may have a kernel.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.AnchorRAM

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open First.Quartic.Inflation Affine.Mixed First.Quartic.LabelScheme
open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators
open GI.FiniteAlgebra GI.Position.Batches Module BasisRAM MulOpposite
open Recursion Adaptive TreeWire GI.Position.Equalizer

namespace Moving

open GI.Position.Batches First.Affine.Chart


open GI.Position.BudgetTest Affine.Principal

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {G : α → Type} [∀ i, Group (G i)] {s u : α → ℕ}
    {π : ∀ i, G i →* Perm (s i)} {l : ∀ i, List (G i)}
    {ρ : ∀ i, RightAction (G i) (Fin (u i))} {t : ∀ i, Fin (u i) → G i}

structure Routes (Γ : Formula.Context α) (π : ∀ i, G i →* Perm (s i))
    (l : ∀ i, List (G i)) (ρ : ∀ i, RightAction (G i) (Fin (u i)))
    (t : ∀ i, Fin (u i) → G i) : Prop where
  faithful : ∀ i, Function.Injective (π i)
  top : ∀ i, listGroup (l i) = ⊤
  degree : Num Γ s
  budget : Num Γ (fun i => 2 ^ s i)
  count : Num Γ u
  gens : PermList Γ (fun i => (l i).map (π i))
  action : PermList Γ (fun i => (l i).map (ρ i).toPerm)
  transport : Indexed Γ (fun i a => (Codec.permutation _).put (π i (t i a)))

namespace Routes

variable (h : Routes Γ π l ρ t)
include h

theorem weaken {e : β → α} (f : Inclusion Γ Δ e) :
    Routes Δ (fun i => π (e i)) (fun i => l (e i)) (fun i => ρ (e i)) (fun i => t (e i)) :=
  ⟨fun i => h.faithful (e i),fun i => h.top (e i),h.degree.weaken f,h.budget.weaken f,
    h.count.weaken f,Word.weaken h.gens f,Word.weaken h.action f,h.transport.weaken f⟩

theorem convert : EqualizerRAM.Convert Γ π (fun i => (ρ i).toPerm) := by
  let w := fun i => GI.Vector.Affine.Frame.direct (π i) (ρ i).toPerm
  have inj (i) : Function.Injective (w i) := by
    unfold w
    rw [← MonoidHom.ker_eq_bot_iff,GI.Vector.Affine.Frame.direct_ker,
      (MonoidHom.ker_eq_bot_iff _).mpr (h.faithful i),bot_inf_eq]
  have all := SelectionRAM.recode π w h.faithful inj l h.top h.degree (h.degree.add h.count)
    h.gens (SumRows.direct l π _ h.degree h.count h.gens h.action)
  refine ⟨h.degree,?_⟩
  intro β Δ e r hr g hg
  have k := h.degree.pull e r hr
  have n := h.count.pull e r hr
  have a := all.atPoint e r hr g hg
  apply Scan.table n
  let m := fun i => u (e i)
  have hi := (k.liftFin m).add (Num.finIndex Δ m)
  apply (((a.liftFin m).apply (j := fun z => Fin.natAdd (s (e z.1)) z.2) hi).sub
    (k.liftFin m)).congr
  intro z
  change (SumRows.disjoint (π (e z.1) (g z.1)) ((ρ (e z.1)).toPerm (g z.1)) _).val -
    s (e z.1) = _
  rw [SumRows.right,Fin.val_natAdd,Nat.add_sub_cancel_left]

theorem moved (a : ∀ i, Fin (u i)) (ha : Num Γ (fun i => (a i).val))
    (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => π i (g i))) :
    Num Γ (fun i => ((ρ i).act (a i) (g i)).val) := by
  apply (((h.convert.table g hg).inv h.count).apply (j := a) ha).congr
  exact fun i => congrArg Fin.val (RightAction.inv_toPerm_apply (ρ i) (g i) (a i))

variable {o : ∀ i, Fin (u i)} (ht : ∀ i j, (ρ i).act (o i) (t i j) = j)

theorem label (a : ∀ i, Fin (u i)) (ha : Num Γ (fun i => (a i).val))
    (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => π i (g i))) :
    Scan.Table Γ (fun i => π i ((Chart.centered (o i) (t i) (ht i)).label (a i) (g i)).val) := by
  have z := h.moved a ha g hg
  have left : Scan.Table Γ (fun i => π i (t i (a i))) := h.transport.atIndex a ha
  have right : Scan.Table Γ (fun i => π i (t i ((ρ i).act (a i) (g i)))) :=
    h.transport.atIndex _ z
  apply Word.congr ((left.mul hg h.degree).mul (right.inv h.degree) h.degree)
  intro i
  simp only [Chart.centered,map_mul,map_inv]

end Routes
end Moving
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
