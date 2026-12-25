module

public import Isomorphism.LogSquared.CoordinateRAM.CorrectionTask
public import GIMachine.Quartic.Elimination.Span

@[expose] public section

/-!
# Extracting the actual scalar by a prime-field solve
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.First.Quartic.Inflation.Affine.Correction

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Coordinate GI.FiniteAlgebra.Transport Module
open GI.LogSquared.Coordinates

/-- Only evaluations on the two true orbits are needed.  Arbitrary
changes of context allow such evaluations at computed group elements. -/
structure Visible {α : Type} (Γ : Context α) (z : α → Task)
    (r : ∀ i, (z i).Reading) : Prop where
  degree : Num Γ (fun i => (z i).m)
  field : Nonunit.Visible Γ (fun i => (z i).B)
  width : Num Γ (fun i => (r i).coords.tests.length)
  basis : Word Γ (fun i => Elimination.rows (r i).coords.tests
    ((z i).samples.gens.map (r i).line))
  observe : ∀ {β : Type} {Δ : Context β} (e : β → α) (a : Γ.Key → Δ.Key),
    (∀ k b, Δ.val (a k) b = Γ.val k (e b)) →
    ∀ g : ∀ b, (z (e b)).H, Scan.Table Δ (fun b => (z (e b)).act (g b)) →
      Word Δ (fun b => (r (e b)).word ((z (e b)).ρ.act (g b) (z (e b)).left)) ∧
      Word Δ (fun b => (r (e b)).word ((z (e b)).ρ.act (g b) (z (e b)).right))

namespace Visible

variable {α : Type} {Γ : Context α} {z : α → Task}
    {r : ∀ i, (z i).Reading}
variable (h : Visible Γ z r)
include h

theorem pull {β : Type} {Δ : Context β} (e : β → α)
    (a : Γ.Key → Δ.Key) (he : ∀ k b, Δ.val (a k) b = Γ.val k (e b)) :
    Visible Δ (fun b => z (e b)) (fun b => r (e b)) :=
  ⟨h.degree.pull e a he,h.field.weaken (e := e) ⟨a,he⟩,h.width.pull e a he,h.basis.pull e a he,
    fun f b hf => h.observe (e ∘ f) (b ∘ a) (fun k c => (hf _ _).trans (he k (f c)))⟩

theorem reindex {β : Type} (e : β → α) :
    Visible (Γ.reindex e) (fun b => z (e b)) (fun b => r (e b)) :=
  h.pull e id (fun _ _ => rfl)

theorem liftFin (n : α → ℕ) : Visible (Γ.bindFin n) (fun b => z b.1) (fun b => r b.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem left : Word Γ (fun i => (r i).word (z i).left) := by
  have hw : Scan.Table Γ (fun i => (z i).act 1) := by
    apply Word.congr (Scan.Table.identity h.degree)
    intro i
    simp only [map_one]
  exact (h.observe id id (fun _ _ => rfl) (fun _ => 1) hw).1.congr fun i => by
    simp only [id_eq,(z i).ρ.act_one]

theorem vanishes : Num Γ (fun i => bit ((z i).left = 0)) := by
  have ht := Elimination.vanishes (p := fun i => (z i).p) (V := fun i => (r i).U)
    (fun i => (r i).coords) (fun i => (r i).read (z i).left) h.left
  apply ht.congr
  intro i
  exact congrArg bit (propext ⟨fun e => (r i).injective (e.trans (r i).zero.symm),
    fun e => e.symm ▸ (r i).zero⟩)

theorem scalar (hv : ∀ i, (z i).left ≠ 0) (c : ∀ i, (z i).F) (w : ∀ i, (z i).V)
    (hw : Word Γ (fun i => (r i).word (w i))) (eq : ∀ i, w i = c i • (z i).left) :
    Word Γ (fun i => (z i).word (c i)) := by
  let a := fun i => (z i).samples
  let d := fun i => (r i).coords
  let T := fun i => (r i).line
  let b := fun i => (r i).read (w i)
  let y := fun i => (a i).solve (d i) (T i) (b i)
  have hs := Elimination.solve a d T b h.field.prime h.field.width h.width
    h.field.basis h.basis hw
  apply (Nonunit.default_zero (fun i => (a i).tests) y h.field.width hs).congr
  intro i
  have he : T i (c i) = b i := ((r i).apply _).trans (congrArg _ (eq i).symm)
  have hy : (y i).getD 0 = c i :=
    (r i).mono (hv i) (((a i).solve_getD (d i) (T i) _ ⟨c i,he⟩).trans he.symm)
  exact congrArg (z i).word hy

end Visible
end GI.RAM.First.Quartic.Inflation.Affine.Correction
