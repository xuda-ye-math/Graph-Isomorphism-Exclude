module

public import Isomorphism.LogSquared.QuotientRAM.Fixing
public import GIMachine.First.Atom.Pointwise.Select

@[expose] public section

/-! # Orbit representatives in forward permutation notation -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.QuotientChief
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m : ℕ} (c : Cover (Fin m))

namespace Calculus
open GI.Sift

def representatives (s : List (Perm m)) (x : Fin m) : List (Perm m) :=
  (orbitReps (domain m).D.ρ x s).map Inv.inv

theorem covers (s : List (Perm m)) (x : Fin m) :
    (representatives s x).length ≤ m ∧
    (∀ r ∈ representatives s x, r ∈ listGroup s) ∧
    ∀ g ∈ listGroup s, ∃ r ∈ representatives s x, r x = g x := by
  let R : RightAction (Perm m) (Fin m) := (domain m).D.ρ
  refine ⟨?_,?_,?_⟩
  · change ((orbitReps R x s).map (fun g : Perm m => g⁻¹)).length ≤ m
    rw [List.length_map]
    exact (orbitReps_length R x s).trans (Fintype.card_fin m).le
  · intro r hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
    exact (listGroup s).inv_mem (orbitReps_inside R x s t ht)
  · intro g hg
    obtain ⟨r,hr,e⟩ := orbitReps_complete R x s ((listGroup s).inv_mem hg)
    refine ⟨r⁻¹,List.mem_map.mpr ⟨r,hr,rfl⟩,?_⟩
    change r⁻¹ x = (g⁻¹)⁻¹ x at e
    rw [inv_inv] at e
    exact e

variable {α : Type} {Γ : Context α} {n : α → ℕ}
    {s : ∀ i, List (Perm (n i))} (hn : Num Γ n) (hs : PermList Γ s)

include hn hs

theorem orbits (x : ∀ i, Fin (n i)) (hx : Num Γ (fun i => (x i).val)) :
    PermList Γ (fun i => representatives (s i) (x i)) := by
  let v := fun i => domain (n i)
  let r := fun i => orbitReps (v i).D.ρ (x i) (s i)
  have a := plain r (Atom.Probe.orbit v s x hn (tables hs) hx)
  let k := fun i => (r i).length
  apply Atom.Probe.mapTables (l := r) (fun _ g => g⁻¹) a.count
  have t := (a.liftFin k).get (hn.liftFin k) (i := Sigma.snd) (Num.finIndex Γ k)
  exact t.inv (hn.liftFin k)

end Calculus

end GI.LogSquared.QuotientChief
end
