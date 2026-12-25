module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Encoding
public import Isomorphism.First.Quartic.Ordinary.TableLocal.Interface
public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Limits

@[expose] public section

/-!
# The all-local split used inside an orbit entry

The top has degree zero, but its ordered generator list still has
one identity for every source generator. The other action uses the
canonical numbering on the affine frame.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.TableLocal.Given

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Faithful.Ordinary.Table.Local

theorem allLocal {α : Type} {Γ : Context α} {d s : α → ℕ} {G : α → Type}
    [∀ i, Group (G i)] (R : ∀ i, Numbered (d i) (s i) (G i))
    (hs : Num Γ s) (gs : PermList Γ (fun i => (R i).gens.map (R i).action)) :
    Given Γ R (fun i => Split.allLocal (R i) (R i).action (R i).injective le_rfl) := by
  refine ⟨Num.const Γ 0,hs,?_,gs⟩
  have c := Atom.Probe.count (l := fun i => (R i).gens) (f := fun i => (R i).action) gs
  exact Atom.Probe.mapTables (l := fun i => (R i).gens) (fun _ _ => (1 : Perm 0)) c
    (Scan.Table.identity (Num.const _ 0))

end GI.Quartic.OrdinaryRAM.TableLocal.Given

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra.Transport
open GI.Quartic.OrdinaryRAM.TableLocal

section One

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {u : M.G →* Perm m}
    (v : Descent.View M u) (hg : GammaHat d M.G)

include v

theorem generators_eq :
    (Codec.permutation m).list.put (M.gens.map u) =
      (Codec.permutation _).list.put ((M.available hg).gens.map (M.available hg).action) := by
  have e := v.size
  subst m
  rw [← v.numbered_eq]
  rfl

theorem reply_eq (z : M.Raw) :
    Solvable.reply (M.available hg).action z = Solvable.reply u z := by
  have e := v.size
  subst m
  rw [← v.numbered_eq]
  rfl

end One

namespace Input

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}
    (h : Input Γ u x w)

include h

theorem directGiven (hg : ∀ a, GammaHat (d a) (M a).G) :
    Given Γ (fun a => (M a).available (hg a)) (fun a => Ordinary.OrbitSolver.split (hg a)) := by
  apply Given.allLocal
  · exact h.degree.congr fun i => (h.view i).some.size.symm
  exact Word.congr h.perms fun i => generators_eq (h.view i).some (hg i)

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Seed

