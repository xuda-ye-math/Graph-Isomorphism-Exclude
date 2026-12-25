module

public import GIReduce.Vector.Affine.SingleExponential.Rows
public import Isomorphism.SingleExponential.Affine.Seed.Chart
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Replies
public import GIMachine.Quartic.Affine.Induced.Numbered

@[expose] public section

/-!
# Lifting both kinds of chart answer in the original point order

Compute the paired kernel and use the same sifting bases as the
mathematical table, with the target generators on the right.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.RAM.Quartic
open GI.SingleExponential
open ShortRead GI.Quartic.Large.Linear.Jobs.ChartRAM

private theorem identityCoset {α : Type} {Γ : Context α} {G : α → Type} [∀ i, Group (G i)]
    {m : α → ℕ} (u : ∀ i, G i →* Perm (m i)) (s : ∀ i, List (G i)) (hm : Num Γ m)
    (hs : PermList Γ (fun i => (s i).map (u i))) :
    Word Γ (fun i => Pullback.coset (u i) ⟨s i,1⟩) := by
  have id : Scan.Table Γ (fun i => u i 1) :=
    Word.congr (Scan.Table.identity hm)
      (fun i => congrArg (Codec.permutation _).put (map_one (u i)).symm)
  exact Word.append hs id

private theorem idReply {n : ℕ} (z : Option (GeneratorCoset (Perm n))) :
    Meet.tag z = Pullback.reply (MonoidHom.id _) z := by
  cases z with
  | none => rfl
  | some b =>
    simp only [Meet.tag,Pullback.reply,Option.map_some,GeneratorCoset.project,
      MonoidHom.coe_id,List.map_id]
    rfl

private theorem onChart {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {u : M.G →* Perm m} (v : Descent.View M u)
    {x : Job M} {w : x.Seed} (C : w.Chart (Origin w)) :
    Lifts.compute (u.comp (Loop w).subtype) (MonoidHom.id _)
      (v.faithful.comp (Loop w).subtype_injective) Function.injective_id
      C.map (w.localGens (Origin w)) = C.lifts := by
  have he := v.size
  subst m
  have h := v.numbered_eq
  subst u
  rfl

namespace Input

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}
    (h : Input Γ u x w) {b : ℕ}
    (L : ∀ a, Job.Seed.Service b (w a) (Origin (w a)))
    (hc : Presented Γ u x w (fun a => (L a).chart))

include h hc in
theorem ordinaryLift (j k : ∀ a, (w a).Row)
    (cell : Word Γ (fun a => Meet.tag ((L a).grid.cell (j a) (k a)))) :
    Word Γ (fun a => Solvable.reply ((u a).comp (Loop (w a)).subtype)
      ((L a).lifted (j a) (k a))) := by
  let src := fun a => (u a).comp (Loop (w a)).subtype
  let tgt := fun a => MonoidHom.id (Perm (L a).chart.n)
  let f := fun a => (L a).chart.map
  let s := fun a => (w a).localGens (Origin (w a))
  let z := fun a => (L a).grid.cell (j a) (k a)
  have hs := fun a => (h.view a).some.faithful.comp (Loop (w a)).subtype_injective
  have ht : ∀ a, Function.Injective (tgt a) := fun _ => Function.injective_id
  have gen := h.localImages (n := fun a => (L a).chart.n) (f := f) hc.2
  have w' := Replies.pullAnswer src tgt hs ht h.degree hc.1 f
    (fun a => ⟨s a,1⟩) z (identityCoset src s h.degree h.localGens)
    (identityCoset (fun a => (tgt a).comp (f a)) s hc.1 gen)
    (cell.congr (fun a => idReply (z a)))
  apply w'.congr
  intro a
  have he : z a = ((L a).atPair (j a) (k a)).answer := (L a).grid_eq _ _
  dsimp only [src,tgt,s,f]
  rw [onChart (h.view a).some,he]
  rfl

end Input
end GI.RAM.First.Quartic.Inflation.Affine.Seed
