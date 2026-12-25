module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Input

@[expose] public section

/-!
# The short-pair part of each corner search

The two nested traversals need only the original permutation tables.
Evaluate each resulting commutator by the same faithful base.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.EscapeRAM.Input

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra Module BasisRAM Equiv
open First.Quartic.Inflation.Affine.Mixed GI.Auxiliary.SingleExponential
open GI.Auxiliary.SingleExponential.Operators.Escape

variable {α : Type} {Γ : Formula.Context α}
    {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {X G F A : α → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Group (G i)] [∀ i, Field (F i)] [∀ i, Ring (A i)]
    [∀ i, Algebra (ZMod (p i)) (F i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    [∀ i, Algebra (F i) (A i)] [∀ i, IsScalarTower (ZMod (p i)) (F i) (A i)]
    {d : ∀ i, Tables.Subset.Domain (X i)} {π : ∀ i, G i →* Perm (X i)}
    {ρ : ∀ i, G i →* A i ≃ₐ[F i] A i} {l : ∀ i, List (G i)}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)}
    (h : Input Γ d π ρ l b)
include h

open scoped commutatorElement

theorem pair (e : ∀ i, Label (A i)) (he : Word Γ (fun i => vector (b i) (e i).val))
    (g t : ∀ i, G i)
    (hg : Scan.Table Γ (fun i => ShortRAM.action (π i) (d i) (g i)))
    (ht : Scan.Table Γ (fun i => ShortRAM.action (π i) (d i) (t i))) :
    Word Γ (fun i => matrix (b i) (pairRows (b i) (ρ i) (e i) (g i) (t i))) := by
  apply twisted h.algebra e he
  apply h.atLabel (fun i => ⁅g i,t i⁆)
  have m := h.degree
  apply Word.congr (((hg.mul ht m).mul (hg.inv m) m).mul (ht.inv m) m)
  intro i
  simp only [commutatorElement_def,map_mul,map_inv]

variable (s : ∀ i, List (G i))
    (hs : PermList Γ (fun i => (s i).map (ShortRAM.action (π i) (d i))))
    (e : ∀ i, Label (A i)) (he : Word Γ (fun i => vector (b i) (e i).val))
include hs he

private theorem block (r : ∀ i, G i)
    (hr : Scan.Table Γ (fun i => ShortRAM.action (π i) (d i) (r i))) :
    Archive.Visible Γ (fun i => vector (b i))
      (fun i => (s i).flatMap (pairRows (b i) (ρ i) (e i) (r i))) := by
  let u := fun i => ShortRAM.action (π i) (d i)
  let k := fun i => (s i).length
  have hn := Atom.Probe.count (l := s) (f := fun i => u i) hs
  have hg := Atom.Probe.entries (l := s) (f := fun i => u i) hs h.degree
  have t := (h.liftFin k).pair (fun z => e z.1) (he.liftFin k)
    (fun z => r z.1) (fun z => (s z.1).get z.2) (hr.liftFin k) hg
  exact Archive.flatMap s (fun i => pairRows (b i) (ρ i) (e i) (r i)) hn
    (archive (h.space.liftFin k) t)

omit hs in
theorem shortPairs :
    Word Γ (fun i => matrix (b i) (pairs (d i) (π i) (h.faithful i) (b i) (ρ i) (e i))) := by
  let a := fun i => Forest.ShortList.short (π i) (h.faithful i) (d i)
  let u := fun i => ShortRAM.action (π i) (d i)
  let k := fun i => (a i).length
  have hn := Atom.Probe.count (l := a) (f := fun i => u i) h.short
  have hg := Atom.Probe.entries (l := a) (f := fun i => u i) h.short h.degree
  have t := (h.liftFin k).block (fun z => a z.1) (h.short.liftFin k)
    (fun z => e z.1) (he.liftFin k) (fun z => (a z.1).get z.2) hg
  exact restore (Archive.flatMap (f := fun i => vector (b i)) a
    (fun i r => (a i).flatMap (pairRows (b i) (ρ i) (e i) r)) hn t)

end GI.RAM.Auxiliary.SingleExponential.EscapeRAM.Input
