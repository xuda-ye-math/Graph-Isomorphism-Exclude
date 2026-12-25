module

public import Isomorphism.LogSquared.CentralRAM.Reps

@[expose] public section

/-! # Compute movement in the linear image using arbitrary lifts -/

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

def twist {G : Type} [Group G] (x g : G) := g⁻¹ * x * g

theorem move (x g : N.G) :
    (Central.moves N.action).act (N.action.left.rangeRestrict x) g =
      N.action.left.rangeRestrict (twist x g) := by
  rw [twist,map_mul,map_mul,map_inv]
  rfl

abbrev valueEq (N : Frame.{0,0,0} p P d) := Central.equality N.coords

def walk (a : U.upper.group) :=
  let _ := valueEq N
  Sift.stages (Central.moves N.action) (N.action.left.rangeRestrict a.val) N.gens ((cap N)^2)

theorem span [Nontrivial N.V] (he : IsField (N.action.intertwiners ⊤)) (a : U.upper.group) :
    (walk U a).length ≤ (cap N)^2 := by
  let _ := valueEq N
  have b := Central.images_length N.action U.upper.group N.gens (cap N) he (bound U he) a
  rw [Central.images,List.length_map] at b
  exact b

variable {ι δ m : α → ℕ} [∀ i, Fact (ι i).Prime] {Y : α → Type} [∀ i, Fintype (Y i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (ι i) (Y i) (δ i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    (h : Data Γ u x) (v : ∀ i, Descent.View (M i) (u i))

include h

theorem twist_read (f g : ∀ i, (M i).G) (a : Scan.Table Γ (fun i => u i (f i)))
    (b : Scan.Table Γ (fun i => u i (g i))) :
    Scan.Table Γ (fun i => u i (twist (f i) (g i))) := by
  apply Word.congr (((b.inv h.degree).mul a h.degree).mul b h.degree)
  intro i
  simp only [twist,map_mul,map_inv]

include v

theorem matchOrbit (f : ∀ i, (M i).G) (a : Scan.Table Γ (fun i => u i (f i))) :
    GI.RAM.First.Affine.Chart.Seed.Matches Γ (fun i => Central.moves (M i).action)
      (fun i => (M i).action.left.rangeRestrict (f i)) u := by
  intro β Δ e r hr g t hg ht
  have w := h.pull (Δ := Δ) e r hr
  have q := Word.pull a (Δ := Δ) e r hr
  apply (test w (fun i => v (e i)) (fun i => twist (f (e i)) (g i))
    (fun i => twist (f (e i)) (t i))
    (twist_read w (fun i => f (e i)) g q hg)
    (twist_read w (fun i => f (e i)) t q ht)).congr
  intro i
  rw [move (N := M (e i)),move (N := M (e i))]

end Abelian

end GI.LogSquared.CentralRAM
end
