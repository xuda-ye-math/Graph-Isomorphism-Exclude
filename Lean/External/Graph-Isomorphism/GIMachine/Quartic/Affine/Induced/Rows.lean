module

public import GIMachine.Quartic.Affine.Principal.Record
public import GIMachine.Quartic.Affine.Change.Action
public import GIMachine.Quartic.Solvable.Evaluate.Affine
public import GIMachine.Quartic.Solvable.Branch.Representatives
public import GIReduce.Vector.Affine.Induced.Route

@[expose] public section

/-!
# Computing the rows of an induced principal module

Membership on the parent's faithful numbering compares cosets of the
embedded child. The capped traversal has exactly the order used by the
semantic restriction. A selected row is obtained by inverse transport
in the parent followed by evaluation of the recorded projection.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Induced

open Formula Image GI.Faithful GI.Vector.Affine GI.Position.Batches
open GI.RAM.Quartic GI.RAM.First.Affine.Chart

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {r : ∀ a, (M a).Restriction}

variable (h : Data Γ u x) (v : ∀ a, Descent.View (M a) (u a))
    (hr : Principal.Recorded Γ u r)

include h v hr

omit [∀ a, DecidableEq (P a)] in
theorem coset_tests :
    Seed.Matches Γ (fun a => cosets (r a).embed.range)
      (fun _ => QuotientGroup.mk 1) u := by
  intro β Δ e port hp y z hy hz
  have hn := h.degree.pull e port hp
  have test := PermList.member (Word.pull hr.child.perms e port hp)
    (hy.mul (hz.inv hn) hn) hn
  apply test.congr
  intro b
  let a := e b
  change bit (u a (y b) * (u a (z b))⁻¹ ∈
    listGroup ((r a).child.gens.map ((u a).comp (r a).embed))) = _
  rw [← map_inv,← map_mul,listGroup_map,(r a).child.generated,Subgroup.map_top]
  have he : ((u a).comp (r a).embed).range = (r a).embed.range.map (u a) := by
    rw [MonoidHom.range_comp]
  rw [he,Subgroup.mem_map_iff_mem (v a).faithful]
  exact congrArg bit (propext (cosets_iff _ _ _).symm)

theorem representatives : PermList Γ (fun a => (r a).reps.map (u a)) := by
  let _ : ∀ a, DecidableEq (r a).Label := fun a => (r a).equality
  exact Seed.stages (fun a => cosets (r a).embed.range) (fun _ => QuotientGroup.mk 1)
    u (fun a => (M a).gens) h.degree h.dimension h.perms (fun a => (r a).bound)
    (coset_tests h v hr)

theorem count : Num Γ (fun a => (r a).reps.length) :=
  Atom.Probe.count (l := fun a => (r a).reps) (f := fun a => u a)
    (representatives h v hr)

theorem rep (i : ∀ a, (r a).Row) (hi : Num Γ (fun a => (i a).val)) :
    Scan.Table Γ (fun a => u a ((r a).rep (i a))) :=
  Atom.Probe.get (l := fun a => (r a).reps) (f := fun a => u a)
    (representatives h v hr) h.degree (i := i) hi

theorem row (i : ∀ a, (r a).Row) (hi : Num Γ (fun a => (i a).val))
    (y : ∀ a, (M a).V) (hy : Word Γ (fun a => Elimination.row (M a).coords.tests (y a))) :
    Word Γ (fun a => Elimination.row (r a).child.coords.tests ((r a).row (y a) (i a))) := by
  let g := fun a => ((r a).rep (i a))⁻¹
  have hg : Scan.Table Γ (fun a => u a (g a)) := by
    apply Word.congr ((rep h v hr i hi).inv h.degree)
    intro a
    simp only [g,map_inv]
  have hz := (h.evaluate (fun a => (v a).faithful) g hg).1
  exact Principal.Recorded.eval h hr (fun a => (M a).action.act (g a) (y a))
    (Change.on_vector h g y hz hy)

end GI.RAM.First.Quartic.Inflation.Affine.Induced
