module

public import Isomorphism.LogSquared.CentralRAM.Conjugation

@[expose] public section

/-! # Ordered lifts of all conjugates of a representative -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.CentralRAM
open GI.Vector.Affine GI.Vector.Affine.Frame GI.FiniteAlgebra
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0,0} p P d} {K : N.NormalNode}

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Principal
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α}
set_option maxRecDepth 3200
set_option maxHeartbeats 650000
namespace Abelian
open GI.FiniteAlgebra.Transport
variable (U : N.AbelianLayer K)

def orbit (a : U.upper.group) := (walk U a).map (twist a.val)

theorem orbit_map (a : U.upper.group) :
    let _ := valueEq N
    (orbit U a).map N.action.left.rangeRestrict =
      Central.images N.action U.upper.group N.gens (cap N) a := by
  let _ := valueEq N
  change _ = (walk U a).map ((Central.moves N.action).act (N.action.left.rangeRestrict a.val))
  rw [orbit,List.map_map]
  exact List.map_congr_left fun g _ => (move (N := N) a.val g).symm

variable {ι δ m : α → ℕ} [∀ i, Fact (ι i).Prime] {Y : α → Type} [∀ i, Fintype (Y i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (ι i) (Y i) (δ i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    (h : Data Γ u x) (v : ∀ i, Descent.View (M i) (u i))
variable [∀ i, Nontrivial (M i).V]
    (he : ∀ i, IsField ((M i).action.intertwiners ⊤))
    {H : ∀ i, (M i).NormalNode} (A : ∀ i, (M i).AbelianLayer (H i))
    (ha : PermList Γ (fun i => (A i).upper.gens.map (u i)))

include h v he

theorem stages_read (y : ∀ i, (A i).upper.group)
    (hy : Scan.Table Γ (fun i => u i (y i).val)) :
    PermList Γ (fun i => (walk (A i) (y i)).map (u i)) := by
  let _ : ∀ i, DecidableEq ((M i).V ≃ₗ[ZMod (ι i)] (M i).V) := fun i => valueEq (M i)
  have b : Num Γ (fun i => cap (M i)) := (h.dimension.mul h.dimension).congr fun i => (sq _).symm
  have c : Num Γ (fun i => (cap (M i))^2) := (b.mul b).congr fun i => (sq _).symm
  exact stages (G := fun i => (M i).G) (X := fun i => (M i).action.left.range)
    (fun i => Central.moves (M i).action) (fun i => (M i).action.left.rangeRestrict (y i).val)
    u (fun i => (M i).gens) h.degree c h.perms (fun i => span (A i) (he i) (y i))
    (matchOrbit h v (fun i => (y i).val) hy)

theorem orbit_read (y : ∀ i, (A i).upper.group)
    (hy : Scan.Table Γ (fun i => u i (y i).val)) :
    PermList Γ (fun i => (orbit (A i) (y i)).map (u i)) := by
  let l := fun i => walk (A i) (y i)
  let n := fun i => (l i).length
  have q := stages_read h v he A y hy
  have e := Atom.Probe.entries (l := l) (f := fun i => u i) q h.degree
  have t := twist_read (h.liftFin n) (fun z => (y z.1).val)
    (fun z => (l z.1).get z.2) (hy.liftFin n) e
  apply Word.congr (Atom.Probe.mapTables (l := l) (fun i => u i ∘ twist (y i).val)
    (Atom.Probe.count (l := l) (f := fun i => u i) q) t)
  intro i
  simp only [orbit,List.map_map,l]

end Abelian

end GI.LogSquared.CentralRAM
end
