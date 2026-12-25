module

public import Isomorphism.LogSquared.CoordinateRAM.CoverView
public import GIMachine.First.Atom.Strip.Iterate

@[expose] public section

/-! # Recover a residual cover element at any requested round -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic

variable {α : Type} {Γ : Formula.Context α}

namespace CoverPlay

open GI.LogSquared.Coordinates.Native.Peel
open GI.RAM.First.Affine.Chart GI.RAM.First.Quartic.Inflation.Affine
open scoped commutatorElement

variable {G : α → Type} [∀ i, Group (G i)] [∀ i, DecidableEq (G i)] [∀ i, Finite (G i)]
    [∀ i, Group.IsPerfect (G i)] {m : α → ℕ} {u : ∀ i, G i →* Perm (m i)}
    {s : ∀ i, List (G i)} {g : ∀ i, G i}
variable (d : Listed Γ u s)

include d
theorem Listed.nextStep (k : α → ℕ) (hk : Num Γ k)
    (hr : Scan.Table Γ (fun i => u i (rest (s i) (g i) (k i)))) :
    Scan.Table Γ (fun i => u i (rest (s i) (g i) (k i + 1))) := by
  obtain ⟨x,y⟩ := d.digitsAt (g := g) k hk hr
  simp only [rest,GI.LogSquared.Coordinates.Native.Peel.residual,commutatorElement_def,map_mul,map_inv]
  exact hr.mul (((x.mul y d.degree).mul (x.inv d.degree) d.degree).mul
    (y.inv d.degree) d.degree) d.degree

theorem Listed.residualAt (hg : Scan.Table Γ (fun i => u i (g i)))
    (k : α → ℕ) (hk : Num Γ k) :
    Scan.Table Γ (fun i => u i (rest (s i) (g i) (k i))) := by
  let w := fun i j => (Codec.permutation (m i)).put (u i (rest (s i) (g i) j))
  let Δ := (Γ.bindFin k).adjoin (fun z => w z.1 z.2.val)
  let n := d.degree.add (Num.const Γ 1)
  refine Word.iterateFin (v := w) hg hk ?_ (n.mul n) ?_
  · have v : Inclusion Γ Δ Sigma.fst := ⟨fun i => some (some i),fun _ _ => rfl⟩
    have t : Inclusion (Γ.bindFin k) Δ id := ⟨some,fun _ _ => rfl⟩
    have h : Scan.Table Δ (fun z => u z.1 (rest (s z.1) (g z.1) z.2.val)) :=
      Word.input Δ none
    have idx : Num Δ (fun z => z.2.val) := (Num.finIndex Γ k).weaken t
    have view : Listed Δ (fun z => u z.1) (fun z => s z.1) := d.pull v
    exact Listed.nextStep (Γ := Δ) (u := fun z => u z.1) (s := fun z => s z.1)
      (g := fun z => g z.1) view (fun z => z.2.val) idx h
  · intro i j _
    rw [← pow_two]
    exact GI.Tables.Size.permutation le_rfl _

end CoverPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
