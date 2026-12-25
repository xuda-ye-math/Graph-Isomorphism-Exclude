module

public import GIMachine.First.Quartic.LabelScheme.Roster
public import GIMachine.Quartic.Affine.Seed.Local
public import GIMachine.Quartic.Affine.Seed.Routes

@[expose] public section

/-!
# Local generators at an arbitrary row of a perfect section

A row is an index into the displayed transversal. Its label, although
abstract, is determined by the position in that list. Schreier tests
use equality of the moved row indices. The generating list of the
factor itself is conjugated in the original numbering.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra.Transport
open GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

namespace Input

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}
    (h : Input Γ u x w)

variable (i j : ∀ a, (w a).Row) (hi : Num Γ (fun a => (i a).val))
    (hj : Num Γ (fun a => (j a).val))

include h hi

include hj in
theorem rowSend :
    Scan.Table Γ (fun a =>
      u a ((w a).send ((w a).index.symm (i a)) ((w a).index.symm (j a)))) := by
  apply Word.congr (((h.position i hi).inv h.degree).mul (h.position j hj) h.degree)
  intro a
  simp only [Job.Seed.send,map_mul,map_inv]

theorem rowFactor : PermList Γ (fun a =>
    ((w a).factorGens ((w a).index.symm (i a))).map (u a)) := by
  apply Word.congr (h.factorGens.conjugates ((h.position i hi).inv h.degree) h.degree)
  intro a
  dsimp only
  apply congrArg (Codec.permutation _).list.put
  rw [initial,Job.Seed.factorGens]
  simp only [List.map_map]
  apply List.map_congr_left
  intro g _
  simp [Function.comp_def]

theorem rowMatches :
    GI.RAM.First.Affine.Chart.Seed.Matches Γ (fun a => (w a).labels)
      (fun a => (w a).index.symm (i a)) u := by
  intro β Δ e r hr g k hg hk
  have v := h.pull e r hr
  have f := hi.pull e r hr
  apply (bit_eq_num (v.moved (fun z => i (e z)) f g hg)
    (v.moved (fun z => i (e z)) f k hk)).congr
  intro z
  apply congrArg bit
  apply propext
  rw [Fin.val_inj,← (w (e z)).index.symm.injective.eq_iff,
    Job.Seed.rowAction_eq,Job.Seed.rowAction_eq]

theorem rowGenerators :
    PermList Γ (fun a => ((w a).labelGens ((w a).index.symm (i a))).map (u a)) := by
  have size : Num Γ (fun a => Fintype.card (w a).Index) := by
    apply h.rows.congr
    intro a
    exact (Fintype.card_congr (w a).index).trans (Fintype.card_fin _) |>.symm
  have t := (QuarticProjection.Cyclic.transversal (ρ := fun a => (w a).labels)
    (x := fun a => (w a).index.symm (i a)) (u := u) (fun a => (M a).gens)
    h.degree size (h.rowMatches i hi) h.perms).2
  apply Word.congr (t.compressed h.degree)
  intro a
  exact congrArg (Codec.permutation _).list.put
    (Atom.Grow.reduce_map (M a).domain (u a) (h.view a).some.faithful _).symm

theorem rowLocal :
    PermList Γ (fun a => ((w a).localGens ((w a).index.symm (i a))).map
      ((u a).comp ((w a).labels.stabilizer ((w a).index.symm (i a))).subtype)) := by
  apply Word.congr (h.rowGenerators i hi)
  intro a
  dsimp only
  apply congrArg (Codec.permutation _).list.put
  rw [Job.Seed.localGens,asMembers,List.map_map]
  exact (List.attach_map_val (l := (w a).labelGens ((w a).index.symm (i a))) (f := u a)).symm

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Seed
