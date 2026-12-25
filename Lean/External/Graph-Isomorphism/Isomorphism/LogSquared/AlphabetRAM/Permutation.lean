module

public import Isomorphism.LogSquared.AlphabetRAM.Locate
public import Isomorphism.LogSquared.AlphabetRAM.Table

@[expose] public section

/-! # Functorial permutations of the element alphabets -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.Alphabet
open GI.LogSquared.QuotientChief
open GI.LogSquared.Wide.Wire.CoordinatePlay (large)
open GI.Tables.Fixed.Recognition
open GI.RAM.First.Affine.Chart
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m k : ℕ} (c : Cover (Fin m))


namespace Elements

open GI.LogSquared.Wide.BuildChain GI.Tables.Fixed
open GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal

variable {c} {d : Cover (Fin k)} {l : ℕ} {f : Cover (Fin l)}

def induced (e : c.denote ≃* d.denote) :=
  ((index c).trans e.toEquiv).trans (index d).symm

theorem identity : induced (c := c) (d := c) (MulEquiv.refl c.denote) = Equiv.refl _ := by
  ext j
  simp [induced]

theorem composition (e : c.denote ≃* d.denote) (g : d.denote ≃* f.denote) :
    induced (c := c) (d := f) (e.trans g) =
      (induced (c := c) (d := d) e).trans (induced (c := d) (d := f) g) := by
  ext j
  simp [induced]

abbrev transport (a : Arrow c d) := induced (c := c) (d := d) a.iso

theorem transport_eq (a : Arrow c d) (j : Fin (reps c).length) :
    index d (transport a j) = a.F.map (index c j) :=
  Equiv.apply_symm_apply (index d) _

variable {α β : Type} {Γ : Context α} {Δ : Context β} {n q : α → ℕ}
    {u : ∀ i, Cover (Fin (n i))} {v : ∀ i, Cover (Fin (q i))}

variable (a : ∀ i, Arrow (u i) (v i))
    (h : Word Γ (fun i => (a i).F.input))
    (s : PermList Γ (fun i => (reps (u i)).map (u i).group.subtype))
    (t : PermList Γ (fun i => (reps (v i)).map (v i).group.subtype))

include h s t

theorem entry (j : ∀ i, Fin (reps (u i)).length) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => (transport (a i) (j i)).val) := by
  have p := Morphism.parse (fun i => (a i).F) h
  let x := fun i => (reps (u i)).get (j i)
  have hr := Morphism.evaluate _ p x (atIndex p.source s j hj)
  apply (position p.target t (fun i => (a i).F.forward (x i)) hr).congr
  intro i
  rw [Morphism.maps]
  rfl

theorem tabulate :
    Word Γ (fun i => table (transport (a i))) := by
  let r := fun i => (reps (u i)).length
  refine writePerm (fun i => transport (a i)) ?_ ?_
  · exact Atom.Probe.count (l := fun i => reps (u i))
      (f := fun i => (u i).group.subtype) s
  exact entry (α := Σ i, Fin (r i)) (Γ := Γ.bindFin r)
    (u := fun z => u z.1) (v := fun z => v z.1)
    (fun z => a z.1) (h.liftFin r) (s.liftFin r) (t.liftFin r)
    (fun z => z.2) (Num.finIndex Γ r)

end Elements

end GI.LogSquared.Alphabet
end
