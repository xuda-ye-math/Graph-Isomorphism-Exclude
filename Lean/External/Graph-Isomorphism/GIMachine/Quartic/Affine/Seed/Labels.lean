module

public import GIMachine.Quartic.Affine.Seed.Generators
public import GIMachine.First.Affine.Chart.Seed.Stages
public import GIMachine.First.Image.Locate

@[expose] public section

/-!
# The ordered orbit of the seed factor

Equality of two labels can be tested by conjugating the seed by the
difference of their representatives and checking membership in the
lifted factor. This computes the orbit without enumerating the section.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine

section One

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {u : M.G →* Perm m} {x : Job M}
    (w : x.Seed)

theorem compare_iff (v : Descent.View M u) (g h : M.G) :
    (u g * (u h)⁻¹)⁻¹ * u w.seed * ((u g * (u h)⁻¹)⁻¹)⁻¹ ∈
      listGroup ((w.factorGens (w.label 1)).map u) ↔ w.label g = w.label h := by
  rw [listGroup_map,w.factorGens_eq,← map_inv,← map_mul,← map_inv,← map_inv,
    ← map_mul,← map_mul,Subgroup.mem_map_iff_mem v.faithful,← w.injective.eq_iff,
    w.factor_label,w.factor_label,w.same]
  exact w.base_iff (w.move (g * h⁻¹) w.elem)

omit [DecidableEq P] in
theorem at_origin (g : M.G) :
    w.labels.act (w.label 1) g = w.label g := by rw [w.label_act,one_mul]

end One

namespace Input

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}
    (h : Input Γ u x w)

include h

theorem same (g k : ∀ a, (M a).G) (hg : Scan.Table Γ (fun a => u a (g a)))
    (hk : Scan.Table Γ (fun a => u a (k a))) :
    Num Γ (fun a => bit ((w a).label (g a) = (w a).label (k a))) := by
  have t := (hg.mul (hk.inv h.degree) h.degree).inv h.degree
  apply (h.factorGens.member ((t.mul h.seed h.degree).mul (t.inv h.degree) h.degree)
    h.degree).congr
  intro a
  exact congrArg bit (propext (compare_iff (w a) (h.view a).some (g a) (k a)))

theorem factorMatches :
    GI.RAM.First.Affine.Chart.Seed.Matches Γ (fun a => (w a).labels)
      (fun a => (w a).label 1) u := by
  intro β Δ e r he g k hg hk
  apply ((h.pull e r he).same g k hg hk).congr
  intro b
  simp only [at_origin]

theorem reps : PermList Γ (fun a => (w a).reps.map (u a)) := by
  have cap := (h.card.mul h.card).congr (fun _ => (pow_two _).symm)
  exact GI.RAM.First.Affine.Chart.Seed.stages (fun a => (w a).labels)
    (fun a => (w a).label 1) u (fun a => (M a).gens) h.degree cap h.perms
    (fun a => (w a).covers.1) h.factorMatches

theorem count : Num Γ (fun a => (w a).reps.length) :=
  h.reps.count.congr (fun _ => List.length_map _)

theorem rows : Num Γ (fun a => (w a).points.length) :=
  h.count.congr (fun _ => (List.length_map _).symm)

end Input
end GI.RAM.First.Quartic.Inflation.Affine.Seed
