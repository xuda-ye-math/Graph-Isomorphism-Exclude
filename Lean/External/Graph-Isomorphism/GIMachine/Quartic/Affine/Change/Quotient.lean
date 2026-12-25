module

public import GIMachine.Quartic.Affine.Change.Outside

@[expose] public section

/-!
# Constructing the quotient packet

The quotient keeps the group and the order of the original generators.
Each vector in the coordinate basis, the cocycle offsets, the action
tensor and the target passes through the same reduction.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Change

open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.RAM.Formula
open GI.RAM.Quartic

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}

theorem quotient_matrix (h : Data Γ u x) (C : ∀ a, (M a).Cut)
    (hc : Word Γ (fun a => rows (M a).coords (C a).rows)) :
    Word Γ (fun a => matrices (C a).upper) := by
  let n := fun a => (M a).gens.length
  have images_in := (h.liftFin n).image Sigma.snd (Num.finIndex Γ n)
  have images_out := project_many (Γ := Γ.bindFin n) (p := fun z => p z.1)
    (V := fun z => (M z.1).V) (fun z => (M z.1).coords) (fun z => (C z.1).rows)
    (fun z => images (M z.1) ((M z.1).gens.get z.2)) (h.prime.liftFin n)
    (h.width.liftFin n) (hc.liftFin n) images_in
  let fields := fun a (g : (M a).G) =>
    (images (C a).upper g).map (values (C a).upper.coords)
  refine collect Codec.nat.list.list (fun a => (M a).gens) fields h.count ?_
  refine images_out.congr (fun z => ?_)
  exact congrArg (Elimination.rows ((C z.1).upper.coords.tests))
    (upper_images (C z.1) ((M z.1).gens.get z.2)).symm

theorem quotient_data (h : Data Γ u x) (C : ∀ a, (M a).Cut)
    (hc : Word Γ (fun a => rows (M a).coords (C a).rows)) :
    Data Γ (M := fun a => (C a).upper) u (fun a => (x a).quotient (C a)) := by
  let coords := fun a => (M a).coords
  let rs := fun a => (C a).rows
  have hb := project_many coords rs (fun a => (M a).coords.gens) h.prime h.width hc h.basis
  have ht := project_one coords rs (fun a => (x a).target) h.prime h.width hc h.target
  have hf := project_many coords rs (fun a => (M a).gens.map (x a).f)
    h.prime h.width hc h.offsets
  refine ⟨h.prime,h.degree,?_,h.perms,hb,?_,quotient_matrix h C hc,ht⟩
  · exact h.width.congr fun a => ((M a).coords.cut_lengths (C a).rows).2.2.2.symm
  · refine hf.congr (fun a => ?_)
    exact congrArg (Elimination.rows (C a).upper.coords.tests) (upper_offsets (C a) (x a)).symm

theorem quotient (h : Data Γ u x) (C : ∀ a, (M a).Cut)
    (hc : Word Γ (fun a => rows (M a).coords (C a).rows)) :
    Word Γ (fun a => packet (M := (C a).upper) (u a) ((x a).quotient (C a))) :=
  (quotient_data h C hc).write

end GI.RAM.First.Quartic.Inflation.Affine.Change
