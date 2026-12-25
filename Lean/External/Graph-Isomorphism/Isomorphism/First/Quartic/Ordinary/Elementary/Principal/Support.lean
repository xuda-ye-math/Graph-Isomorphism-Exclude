module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Signed
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Directions
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Comparison

@[expose] public section

/-!
# The exact supporter test on a slot of a live entry

The paired algebra retains correlations between the two actions.
The kernel uses only differences of the selected slot. The final
zero test applies the requested projector on the leaf.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.RAM.First.Quartic.Inflation.Affine.Data

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.FiniteAlgebra
open GI.Abelian.Types

variable {α : Type} {Γ : Context α} {p d m n : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M N : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} (h : Data Γ u x)
    {v : ∀ a, (N a).G →* Perm (n a)} {y : ∀ a, Job (N a)} (r : Data Γ v y)

include h r

variable (c : ∀ a, Descent.View (M a) (u a)) (w : ∀ a, Descent.View (N a) (v a))
    (A : ∀ a, (M a).Source (N a)) (s : ∀ a, List (N a).G)
    (hs : PermList Γ (fun a => (s a).map (v a)))
    (he : PermList Γ (fun a => (N a).gens.map ((u a).comp (A a).embed)))

include c w hs he

set_option maxHeartbeats 520000 in
theorem jointSupported (xs : ∀ i, List (M i).V)
    (hx : Word Γ (fun i => Elimination.rows (M i).coords.tests (xs i)))
    (a : ∀ i, Index (N i).action (listGroup (s i)))
    (ha : Word Γ (fun i => Elimination.row (N i).coords.endomorphisms.tests (a i).val.val)) :
    Num Γ (fun i => bit (supported (A i).ambient (N i).action (s i)
      (M i).coords (N i).coords (xs i) (a i) = true)) := by
  let ys := fun i => signed (A i).ambient (N i).action (s i)
  let ts := fun i => algebraRows (A i).ambient (N i).action (s i) (M i).coords (N i).coords
  let ks := fun i => killed (A i).ambient (N i).action (s i) (M i).coords (N i).coords (xs i)
  have ht := h.jointAdjoin r ys (h.jointSigned r c w A s hs he)
  have hk := h.jointAnnihilator r xs hx ts ht
  exact h.jointChecks r ks hk (fun i => (a i).val.val) ha


end GI.RAM.First.Quartic.Inflation.Affine.Data

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.First.Image

variable {α : Type} {Γ : Formula.Context α} {u : α → Source}

theorem Fields.supported (h : Fields Γ u)
    (a : ∀ i, (u i).Label)
    (ha : Word Γ (fun i => (u i).projection (a i)))
    (j : ∀ i, Fin (u i).x.F.m) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => bit ((u i).scan.test (a i) (j i) = true)) :=
  h.entry.jointSupported h.leaf (fun i => (u i).original) (fun i => (u i).view)
    (fun i => (u i).task.leaf.source) (fun i => (u i).gamma) h.gamma h.ambient
    (fun i => (u i).directions (j i)) (h.directions j hj) a ha

theorem Fields.incident (h : Fields Γ u)
    (a : ∀ i, (u i).Label)
    (ha : Word Γ (fun i => (u i).projection (a i)))
    (p : ∀ i, Fin (u i).x.u.degree) (hp : Num Γ (fun i => (p i).val)) :
    Num Γ (fun i => bit ((u i).scan.test (a i) ((u i).x.F.owner (p i)) = true)) :=
  h.supported a ha (fun i => (u i).x.F.owner (p i)) (Layers.Visible.owner h.parts.1 p hp)


end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
