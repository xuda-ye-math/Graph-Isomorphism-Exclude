module

public import GIMachine.Quartic.Affine.Induced.Route
public import GIReduce.Bound.Ordinary.TopPrincipal.Matrix
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply

@[expose] public section

/-!
# Moving a child answer into an ambient table cell

The conjugation is applied to every ordered generator and to the
representative. The representative alone receives the final shift.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Induced

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic

section

variable {α : Type} {Γ : Context α} {n : α → ℕ} {G H : α → Type}
    [∀ i, Group (G i)] [∀ i, Group (H i)] (u : ∀ i, G i →* Perm (n i))
    (f : ∀ i, H i →* G i) (k : ∀ i, G i) (hn : Num Γ n)
    (hk : Scan.Table Γ (fun i => u i (k i)))

include hn hk

theorem conjugate (z : ∀ i, Option (GeneratorCoset (H i)))
    (hz : Word Γ (fun i => Solvable.reply ((u i).comp (f i)) (z i))) :
    Word Γ (fun i => Solvable.reply
      ((u i).comp ((MulAut.conj (k i)⁻¹).toMonoidHom.comp (f i))) (z i)) := by
  let l := fun i => Solvable.generators (z i)
  let a := fun i => (u i).comp (f i)
  let b := fun i => (u i).comp ((MulAut.conj (k i)⁻¹).toMonoidHom.comp (f i))
  have e (i) (g : H i) : (u i (k i))⁻¹ * a i g * u i (k i) = b i g := by
    change _ = u i (MulAut.conj (k i)⁻¹ (f i g))
    rw [MulAut.conj_apply,inv_inv,map_mul,map_mul,map_inv]
    rfl
  obtain ⟨hl,hy⟩ := Solvable.parts a z hn hz
  apply Solvable.assemble b z (Solvable.absent a z hz)
  · apply Atom.Probe.mapTables (l := l) (fun i => b i)
      (Atom.Probe.count (l := l) (f := fun i => a i) hl)
    have g := Atom.Probe.entries (l := l) (f := fun i => a i) hl hn
    let m := fun i => (l i).length
    have h : Scan.Table (Γ.bindFin m) (fun i => u i.1 (k i.1)) := Word.liftFin hk m
    have n' := hn.liftFin m
    exact Word.congr (((h.inv n').mul g n').mul h n') fun i =>
      congrArg (Codec.permutation _).put (e _ _)
  exact Word.congr (((hk.inv hn).mul hy hn).mul hk hn) fun i =>
    congrArg (Codec.permutation _).put (e _ _)

end

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {C : ∀ a, (M a).Restriction}

variable (h : Data Γ u x) (v : ∀ a, Descent.View (M a) (u a))
    (r : Principal.Recorded Γ u C)

include h v r

theorem lifted (i j : ∀ a, (C a).Row)
    (hi : Num Γ (fun a => (i a).val)) (hj : Num Γ (fun a => (j a).val))
    (z : ∀ a, (C a).child.Clipped)
    (hz : Word Γ (fun a => Solvable.reply ((u a).comp (C a).embed) (z a).data)) :
    Word Γ (fun a => Solvable.reply (u a) ((C a).liftCell (i a) (j a) (z a)).data) := by
  have left := rep h v r i hi
  have right := rep h v r j hj
  have s : Scan.Table Γ (fun a => u a (((C a).rep (i a))⁻¹ * (C a).rep (j a))) :=
    Word.congr ((left.inv h.degree).mul right h.degree) fun a => by simp only [map_mul,map_inv]
  exact Solvable.shift u (fun a => (MulAut.conj ((C a).rep (i a))⁻¹).toMonoidHom.comp
    (C a).embed) (fun a => ((C a).rep (i a))⁻¹ * (C a).rep (j a))
    (fun a => (z a).data) h.degree s
    (conjugate u (fun a => (C a).embed) (fun a => (C a).rep (i a))
      h.degree left (fun a => (z a).data) hz)

end GI.RAM.First.Quartic.Inflation.Affine.Induced
