module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Moving.Images
public import GIMachine.First.Quartic.Projection.Cyclic.Spread
public import GIMachine.First.Image.Locate
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.SlotOrbit

@[expose] public section

/-!
# Scanning the orbit of a listed position

The action on generators is not sufficient on its own. Our input
supplies a uniform formula for the image of the position under every
represented group element. This gives the exact ordered Schreier list
and the ordered transversal, including any repeated generators.
-/

noncomputable section

namespace GI.RAM.First.Quartic.OrbitScan

open Formula Image GI.Faithful GI.RAM.Quartic.Spectral GI.Vector.Coordinates
open GI.Vector.Coordinates.Decompose.Effective GI.RAM.First.Affine.Chart LabelScheme
open Atom.Probe

variable {α : Type} {Γ : Context α} {m : α → ℕ}
    {G X : α → Type} [∀ i, Group (G i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {u : ∀ i, G i →* Perm (m i)} {π : ∀ i, G i →* Equiv.Perm (X i)}
    {a : ∀ i, X i} {xs : ∀ i, List (X i)}

def Moves (Γ : Context α) (u : ∀ i, G i →* Perm (m i))
    (π : ∀ i, G i →* Equiv.Perm (X i)) (xs : ∀ i, List (X i)) (a : ∀ i, X i) :=
  ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
    ∀ g : ∀ z, G (e z), Scan.Table Δ (fun z => u (e z) (g z)) →
      At Δ (fun z => xs (e z)) (fun z => (RightAction.ofPerm (π (e z))).act (a (e z)) (g z))

variable (h : Moves Γ u π xs a) (ord : ∀ i, Listing (xs i))
    (hm : Num Γ m) (hn : Num Γ (fun i => (xs i).length))
    (s : ∀ i, List (G i)) (hs : PermList Γ (fun i => (s i).map (u i)))

omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem same {b : ∀ i, X i} (ord : ∀ i, Listing (xs i))
    (ha : At Γ xs a) (hb : At Γ xs b) : Num Γ (fun i => bit (a i = b i)) := by
  apply (bit_eq_num (ha.rank ord) (hb.rank ord)).congr
  intro i
  exact congrArg bit (propext (Fin.val_injective.eq_iff.trans (ord i).rank.injective.eq_iff))

include h ord

omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem tests : Seed.Matches Γ (fun i => RightAction.ofPerm (π i)) a u := by
  intro β Δ e r hr g w hg hw
  exact same (fun z => ord (e z)) (h e ⟨r,hr⟩ g hg) (h e ⟨r,hr⟩ w hw)

include hm hn hs

theorem transversal :
    PermList Γ (fun i => (Sift.orbitReps (RightAction.ofPerm (π i)) (a i) (s i)).map (u i)) ∧
    PermList Γ (fun i => (Sift.stabilizerList (RightAction.ofPerm (π i)) (a i) (s i)).map (u i)) :=
  QuarticProjection.Cyclic.transversal (ρ := fun i => RightAction.ofPerm (π i)) (x := a)
    (u := u) s hm (hn.congr fun i => (ord i).length) (tests h ord) hs

end GI.RAM.First.Quartic.OrbitScan

