module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreTests
public import GIMachine.First.Quartic.Projection.Cyclic.Spread

@[expose] public section

/-! # Read the stabilizer of each mark by comparing its two images -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction
open GI.FiniteAlgebra.Transport GI.LogSquared.Positions
variable {G P : α → Type} [∀ i, Group (G i)] [∀ i, DecidableEq (G i)]
    [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)] {n : α → ℕ}
    (D : ∀ i, GI.Service.Domain (G i) (P i)) (u : ∀ i, G i →* Perm (n i))
    (hu : ∀ i, Function.Injective (u i)) (hn : Num Γ n)
    (hp : Num Γ (fun i => Fintype.card (P i)))


open GI.RAM.ShortRead GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection

variable {Y : α → Type} (f : ∀ i, Y i → Bits)
    {Z : ∀ i, Y i → Type}
    [∀ i y, Fintype (Z i y)] [∀ i y, DecidableEq (Z i y)]
    (ρ : ∀ i y, RightAction (G i) (Z i y)) (p : ∀ i y, Z i y)

def ReadsMarks (Γ : Formula.Context α) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ y : ∀ i, Y (e i), Word Δ (fun i => f (e i) (y i)) →
      Num Δ (fun i => Fintype.card (Z (e i) (y i))) ∧
      Seed.Matches Δ (fun i => ρ (e i) (y i)) (fun i => p (e i) (y i)) (fun i => u (e i))

include hu hn hp in
theorem runMarks (l : ∀ i, List (Y i)) (base : ∀ i, List (G i))
    (hb : PermList Γ (fun i => (base i).map (u i))) (hl : Archive.Visible Γ f l)
    (read : ReadsMarks u f ρ p Γ) :
    PermList Γ (fun i => (Tests.loop (D i)
      (fun y => Sift.stabilizerList (ρ i y) (p i y)) (l i) (base i)).map (u i)) := by
  refine runTests D u hu hn hp (fun i y => Sift.stabilizerList (ρ i y) (p i y)) l base hb hl.count ?_
  intro β Δ e inc j hj t ht
  obtain ⟨m,he⟩ := inc
  obtain ⟨hy,hm⟩ := read (e := e) ⟨m,he⟩ (fun i => (l (e i)).get (j i))
    ((hl.pull e m he).get j hj)
  exact (Cyclic.transversal (Γ := Δ) (u := fun i => u (e i))
    (ρ := fun i => ρ (e i) ((l (e i)).get (j i))) (x := fun i => p (e i) ((l (e i)).get (j i)))
    t (hn.weaken (e := e) ⟨m,he⟩) hy hm ht).2

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
