module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Assembly.Conjugates

@[expose] public section

/-!
# Enumerating kernel conjugates and the labels above them

The kernel itself can have very large index. Its conjugacy orbit is
bounded by the square of the point degree. Only the containing subgroup
uses a transversal search with the image cap.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

namespace Pass

variable (x : Pass) (D : x.Supply)

abbrev roster := D.roster x.ρ x.a.R.points x.faithful x.a.R.complete (internal x.s)
abbrev labels := D.labels x.ρ x.a.R.points x.faithful x.a.R.complete (internal x.js)

abbrev Ω := Selection.Flag.Orbit D.V
abbrev σ := Selection.Flag.move D.V
abbrev mark := Selection.Flag.atConjugate D.V

abbrev decΩ : DecidableEq (x.Ω D) :=
  Selection.Flag.decOrbit x.ρ x.a.R.points x.faithful x.a.R.complete D.V D.vs D.hv

abbrev finΩ : Fintype (x.Ω D) :=
  let _ := x.decΩ D
  Fintype.ofList _ (D.full x.ρ x.a.R.points x.faithful x.a.R.complete
    (internal x.s) (internal_generated _) (internal x.js) (internal_generated _))

def products := (x.roster D).flatMap fun a => (x.labels D).map fun t => t.val*a

def catalog : Labels where
  H := x.H
  X := x.Ω D
  finite := x.finΩ D
  dec := x.decΩ D
  ρ := x.σ D
  x := QuotientGroup.mk 1
  l := x.products D
  full := by
    rw [products,List.map_flatMap]
    simp only [List.map_map,Function.comp_def]
    exact D.full x.ρ x.a.R.points x.faithful x.a.R.complete (internal x.s)
      (internal_generated _) (internal x.js) (internal_generated _)
  n := x.a.n
  u := x.u

end Pass

variable {α β : Type} {Γ : Formula.Context α} {x : α → Pass}
    {D : ∀ i, (x i).Supply}

namespace Supplied

variable (h : Supplied Γ x D)
include h

theorem pull {Δ : Formula.Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ j z, Δ.val (r j) z = Γ.val j (e z)) :
    Supplied Δ (fun z => x (e z)) (fun z => D (e z)) :=
  ⟨h.known.pull e r he,Word.pull h.lower e r he,Word.pull h.upper e r he⟩

theorem liftFin (k : α → ℕ) :
    Supplied (Γ.bindFin k) (fun z => x z.1) (fun z => D z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem roster : PermList Γ (fun i => ((x i).roster (D i)).map (x i).u) := by
  let : ∀ i, DecidableEq (Selection.Flag.Orbit (D i).K) :=
    fun i => Selection.Flag.decOrbit (x i).ρ (x i).a.R.points
      (x i).faithful (x i).a.R.complete (D i).K (D i).ks (D i).hk
  exact Seed.stages (fun i => Selection.Flag.move (D i).K) (fun _ => QuotientGroup.mk 1)
    (fun i => (x i).u) (fun i => internal (x i).s) h.known.scene.degree
    h.known.scene.fuel h.known.internal_gens
    (fun i => (D i).roster_length (x i).ρ (x i).a.R.points
      (x i).faithful (x i).a.R.complete (internal (x i).s))
    (conjugate_matches (x := x) (fun i => (D i).K) (fun i => (D i).ks)
      (fun i => (D i).hk) h.known.scene.degree h.lower)

theorem labels : PermList Γ (fun i => ((x i).labels (D i)).map (x i).jact) := by
  let vs := fun i => (D i).vs
  have hm : Seed.Matches Γ (fun i => cosets (listGroup (vs i)))
      (fun _ => QuotientGroup.mk 1) (fun i => (x i).jact) :=
    coset_matches (fun i => (x i).jact) (fun i => (x i).injective_j) vs
      h.known.scene.degree h.upper
  exact Solvable.Selection.tails_word (fun i => listGroup (vs i))
    (fun i => (x i).jact) (fun i => internal (x i).js)
    (fun i => Sift.fastMember (x i).η (x i).a.R.points (vs i))
    (fun i => Sift.fastMember_correct _ (x i).faithful_j _ (x i).a.R.complete (vs i))
    h.known.scene.degree h.known.scene.cap h.known.internal_terminal
    (fun i => by unfold vs; rw [(D i).hv]; exact (D i).small) hm

end Supplied
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

