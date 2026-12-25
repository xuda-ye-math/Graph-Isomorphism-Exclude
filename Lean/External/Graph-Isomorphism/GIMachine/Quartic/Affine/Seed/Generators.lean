module

public import GIMachine.Quartic.Affine.Seed.Input
public import GIMachine.First.Image.Normal

@[expose] public section

/-!
# Lifted generators of the distinguished factor

The identity already occurs in the ordered list of representatives.
Its uniqueness there removes the conjugation in the first factor.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra.Transport

section One

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {u : M.G →* Perm m} {x : Job M}
    (w : x.Seed)

theorem position_mem (j : w.Index) : w.pos j ∈ w.reps := by
  unfold Job.Seed.pos
  cases h : w.reps.find? fun g => decide (w.label g = j)
  · exact w.first
  · exact List.mem_of_find?_eq_some h

theorem position_eq (g : M.G) (hg : g ∈ w.reps) : w.pos (w.label g) = g := by
  have hin : Set.InjOn w.label {y | y ∈ w.reps} :=
    List.inj_on_of_nodup_map w.nodup
  exact hin (position_mem w _) hg (w.pos_spec _)

theorem initial : w.factorGens (w.label 1) = w.gens.map w.U.subtype := by
  rw [Job.Seed.factorGens,position_eq w 1 w.first]
  simp

theorem factorMap (v : Descent.View M u) :
    (w.factorGens (w.label 1)).map u =
      Image.normal (w.upper.gens.map u) (u w.seed :: w.lower.gens.map u) := by
  let D := M.domain.restrict w.U
  let f := u.comp w.U.subtype
  have hf := v.faithful.comp w.U.subtype_injective
  have hi : w.upperList.map f = w.upper.gens.map u := by
    rw [Job.Seed.upperList,asMembers,List.map_map]
    exact List.attach_map_val (l := w.upper.gens) (f := u)
  have hl : w.relations.map f = w.lower.gens.map u := by
    rw [Job.Seed.relations,asMembers,List.map_map,List.map_map]
    exact List.attach_map_val (l := w.lower.gens) (f := u)
  rw [initial,List.map_map]
  change (NormalList.compute D.ρ D.points w.upperList (w.elem :: w.relations)).map f = _
  rw [Image.normal_map D.ρ D.faithful D.points D.covers f hf v.size,hi,List.map_cons,hl]
  rfl

end One

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}

theorem Input.factorGens (h : Input Γ u x w) :
    PermList Γ (fun a => ((w a).factorGens ((w a).label 1)).map (u a)) := by
  apply Word.congr (h.hi.normal (h.lo.cons h.seed) h.degree)
  intro a
  exact congrArg (Codec.permutation (m a)).list.put (factorMap (w a) (h.view a).some).symm

end GI.RAM.First.Quartic.Inflation.Affine.Seed
