module

public import GIMachine.Quartic.Affine.Principal.Bits
public import GIMachine.Quartic.Affine.Principal.Criterion
public import GIMachine.Quartic.Solvable.Evaluate.AffineInterface

@[expose] public section

/-!
# Controlled adjoint tests

Each matrix is read by evaluating one product of two listed elements.
The repeated comparisons involve the ambient generators and the current
node generators, never all elements of either group.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.First.Quartic.LabelScheme

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    (ev : Evaluates) (h : Data Γ u x) (hu : ∀ a, Function.Injective (u a))

include ev h hu

theorem product_word (g y : ∀ a, (M a).G)
    (hg : Scan.Table Γ (fun a => u a (g a)))
    (hy : Scan.Table Γ (fun a => u a (y a))) :
    Word Γ (fun a => imageWord (M a) (g a * y a)) := by
  refine (ev h hu _ ?_).1
  apply Word.congr (hg.mul hy h.degree)
  intro a
  simp only [map_mul]

theorem central_num (g : ∀ a, (M a).G)
    (hg : Scan.Table Γ (fun a => u a (g a))) :
    Num Γ (fun a => bit (g a ∈ (M a).Scalars)) := by
  let n := fun a => (M a).gens.length
  let y := fun z : Σ a, Fin (n a) => (M z.1).gens.get z.2
  let f := fun z : Σ a, Fin (n a) => g z.1
  let hu' := fun z : Σ a, Fin (n a) => hu z.1
  have hy := (h.liftFin n).generator Sigma.snd (Num.finIndex Γ n)
  have hx := hg.liftFin n
  have hw := equal_num (product_word ev (h.liftFin n) hu' f y hx hy)
    (product_word ev (h.liftFin n) hu' y f hy hx)
  apply (bit_forall h.count (q := fun a j =>
    imageWord (M a) (g a * (M a).gens.get j) =
      imageWord (M a) ((M a).gens.get j * g a)) hw).congr
  exact fun a => congrArg bit (propext (central_iff (M a) _).symm)

theorem scalar_num (l : ∀ a, List (M a).G)
    (hl : PermList Γ (fun a => (l a).map (u a))) :
    Num Γ (fun a => bit ((M a).adjointFrame.linearTest (l a) = true)) := by
  let n := fun a => (l a).length
  have hn := Atom.Probe.count (l := l) (f := fun a => u a) hl
  have he := Atom.Probe.entries (l := l) (f := fun a => u a) hl h.degree
  have hh := central_num ev (h.liftFin n) (fun z => hu z.1) (fun z => (l z.1).get z.2) he
  apply (bit_forall hn (q := fun a i => (l a).get i ∈ (M a).Scalars) hh).congr
  intro a
  apply congrArg bit
  rw [scalar_criterion]
  exact propext (forall_congr' fun i => central_iff (M a) _)

end GI.RAM.First.Quartic.Inflation.Affine.Principal
