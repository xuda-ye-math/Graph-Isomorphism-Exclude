module

public import GIMachine.Quartic.Solvable.Evaluate.AffineInterface
public import GIMachine.Quartic.Solvable.Evaluate.Operations

@[expose] public section

/-!
# Evaluating an affine frame under any faithful numbering
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Evaluate

section

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d}
    {G : Type} [Group G] [DecidableEq G]

private def numbering (u : G →* Perm m) (hu : Function.Injective u) : Atom.View where
  G := G
  X := Fin m
  D := {
    ρ := RightAction.ofPerm u
    faithful := by rw [RightAction.toPerm_ofPerm]; exact hu
    points := List.finRange m
    covers := List.mem_finRange
    nodup := List.nodup_finRange m }
  n := m
  e := Equiv.refl _
  order := List.map_id _

private theorem agrees (u : G →* Perm m) (hu : Function.Injective u) (g : G) :
    (numbering u hu).act g = u g := by
  change (Equiv.refl (Fin m)).permCongrHom ((RightAction.ofPerm u).toPerm g) = _
  rw [RightAction.toPerm_ofPerm]
  rfl

private def bundle (x : Job M) (u : M.G →* Perm m) (hu : Function.Injective u) : Action where
  view := numbering u hu
  p := p
  V := M.V
  ρ := M.action
  a := M.coords
  f := x.f
  law := x.cocycle

end

theorem Data.evaluate {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    (h : Data Γ u x) (hu : ∀ a, Function.Injective (u a))
    (g : ∀ a, (M a).G) (hg : Scan.Table Γ (fun a => u a (g a))) :
    Word Γ (fun a => imageWord (M a) (g a)) ∧
    Word Γ (fun a => row (M a).coords ((x a).f (g a))) := by
  let A := fun i => bundle (x i) (u i) (hu i)
  let n := fun i => (M i).gens.length
  have k : Known Γ A := ⟨h.degree,h.prime,h.width,h.basis⟩
  have hp : PermList Γ (fun i => (M i).gens.map (A i).view.act) := by
    apply Word.congr h.perms
    intro i
    apply congrArg (Codec.permutation (m i)).list.put
    apply List.map_congr_left
    exact fun y _ => (agrees (u i) (hu i) y).symm
  have ht : Scan.Table Γ (fun i => (A i).view.act (g i)) :=
    Word.congr hg fun i => congrArg (Codec.permutation (m i)).put
      (agrees (u i) (hu i) (g i)).symm
  exact k.evaluate (fun i => (M i).gens) (fun i => (M i).generated) hp
    ((h.liftFin n).image Sigma.snd (Num.finIndex Γ n))
    ((h.liftFin n).offset Sigma.snd (Num.finIndex Γ n)) g ht

theorem evaluates : Evaluates := by
  intro α Γ p d m hp P hP M u x
  exact Data.evaluate (M := M)

end GI.RAM.First.Quartic.Inflation.Affine
