module

public import Isomorphism.LogSquared.CoreRAM.Clock
public import GITheory.Bound.Enumeration.Scale
public import GIMachine.First.Atom.View
public import GIMachine.First.Image.Membership
public import GITheory.Bound.Quartic.Scale
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Radical.Run
public import GIReduce.Vector.Homogeneous.Quartic.System.Centralizer

@[expose] public section

/-!
# Finite input and output of two quotient-group routines
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Service GI.Vector.Homogeneous.Split GI.Vector.Homogeneous.Terminal

def KernelTest {α : Type} (Γ : Context α) (v : α → Atom.View)
    {L : α → Type} [∀ i, Group (L i)] (π : ∀ i, (v i).G →* L i) : Prop :=
  ∀ {β : Type} {Δ : Context β} (e : β → α) (r : Γ.Key → Δ.Key),
    (∀ j b, Δ.val (r j) b = Γ.val j (e b)) →
    ∀ g : ∀ i, (v (e i)).G, Scan.Table Δ (fun i => (v (e i)).act (g i)) →
      Num Δ (fun i => bit (π (e i) (g i) = 1))

def Computes : Prop :=
  ∀ {α : Type} {Γ : Context α} (v : α → Atom.View) (L : α → Type) [∀ i, Group (L i)]
    (π : ∀ i, (v i).G →* L i) (hπ : ∀ i, Function.Surjective (π i))
    (d : α → ℕ) (hg : ∀ i, GammaHat (d i) (L i))
    (s : ∀ i, List (v i).G) (hs : ∀ i, listGroup (s i) = ⊤)
    (test : ∀ i, (v i).G → Bool) (ht : ∀ i g, test i g ↔ π i g = 1),
    Num Γ (fun i => (v i).n) → Num Γ d → Num Γ (fun i => GI.LogSquared.CoreRAM.Clock.work (d i)) →
    (∀ i, 5 ≤ d i) → PermList Γ (fun i => (s i).map (v i).act) →
    KernelTest Γ v π →
    PermList Γ (fun i => (GI.Vector.Homogeneous.Terminal.Radical.compute (v i).D (π i)
      (hπ i) (hg i) (s i) (hs i) (test i) (ht i)).node.gens.map (v i).act)

def Centralizes : Prop :=
  ∀ {α : Type} {Γ : Context α} (v : α → Atom.View) (L : α → Type) [∀ i, Group (L i)]
    (π : ∀ i, (v i).G →* L i) (hπ : ∀ i, Function.Surjective (π i))
    (d : α → ℕ)
    (s : ∀ i, List (v i).G) (hs : ∀ i, listGroup (s i) = ⊤)
    (t : ∀ i, List (v i).G) (ht : ∀ i, listGroup (t i) = (π i).ker)
    (a : ∀ i, (v i).G) (ha : ∀ i, SimpleAt (π i (a i)))
    (hp : ∀ i, Group.IsPerfect (Atoms.hull (π i (a i))))
    (hg : ∀ i, GammaHat (d i) (Atoms.hull (π i (a i)))) (l : ∀ i, List (v i).G),
    Num Γ (fun i => (v i).n) → Num Γ d → Num Γ (fun i => GI.LogSquared.CoreRAM.Clock.work (d i)) →
    (∀ i, 5 ≤ d i) → PermList Γ (fun i => (s i).map (v i).act) →
    PermList Γ (fun i => (t i).map (v i).act) →
    Scan.Table Γ (fun i => (v i).act (a i)) →
    PermList Γ (fun i => (l i).map (v i).act) →
    PermList Γ (fun i => (Atoms.centralize (v i).D (π i) (hπ i) (s i) (hs i) (t i) (ht i)
      (a i) (ha i) (hp i) (hg i) (l i)).map (v i).act)

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical
