module

public import Isomorphism.LogSquared.ClassRAM.Marker
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Pivot
public import GIMachine.First.Affine.Chart.Letters.Last

@[expose] public section

/-! # Testing stabilizers of suffixes by commutation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ClassPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Star.ShortBase

variable {α : Type} {Γ : Formula.Context α}

theorem suffix_iff {G : Type} [Group G] [DecidableEq G] (x : G) (A : Star.Listing G)
    (j : ℕ) (g : G) :
    g ∈ (Star.fixed (action x) ((points x A).drop j)).group ↔
      ∀ z ∈ (A.elements.drop j).map (fun y => y*x*y⁻¹), z*g = g*z := by
  rw [Star.fixed_iff,points,← List.map_drop]
  simp only [List.forall_mem_map]
  apply forall_congr'
  intro y
  apply imp_congr_right
  intro _
  rw [Subtype.ext_iff]
  change g⁻¹ * (y*x*y⁻¹) * g = y*x*y⁻¹ ↔ _
  rw [mul_assoc]
  constructor
  · intro e
    exact (mul_inv_cancel_left g _).symm.trans (congrArg (g * ·) e)
  intro e
  rw [e,inv_mul_cancel_left]

variable {T : α → Type} [∀ i, Group (T i)] {n : α → ℕ} {f : ∀ i, T i →* Perm (n i)}

theorem centralizes (hn : Num Γ n) (inj : ∀ i, Function.Injective (f i))
    (l : ∀ i, List (T i)) (w : PermList Γ (fun i => (l i).map (f i)))
    (g : ∀ i, T i) (hg : Scan.Table Γ (fun i => f i (g i))) :
    Num Γ (fun i => bit (∀ z ∈ l i, z * g i = g i * z)) := by
  let m := fun i => (l i).length
  have x := Atom.Probe.entries (l := l) (f := fun i => ⇑(f i)) w hn
  have y := Word.liftFin hg m
  apply First.Affine.Chart.Letters.every (l := l) (w.count.congr fun _ => List.length_map _)
  apply (QuarticProjection.equal (hn.liftFin m)
    (x.mul y (hn.liftFin m)) (Scan.Table.mul y x (hn.liftFin m))).congr
  intro i
  exact congrArg bit (propext (by rw [← map_mul,← map_mul,(inj i.1).eq_iff]))

end GI.LogSquared.Wide.Wire.ClassPlay
end
