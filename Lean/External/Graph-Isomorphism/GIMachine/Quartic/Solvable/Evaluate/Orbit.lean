module

public import GIMachine.Quartic.Solvable.Evaluate.Tagged

@[expose] public section

/-!
# Auxiliary words on a Schreier transversal

Expansion computes products and inverses on the existing rows. Pruning
uses only the original numbering. A surviving row retrieves its word by
matching its faithful permutation against the unpruned rows.
-/

noncomputable section

namespace GI.RAM.Quartic.Evaluate

open Formula First First.Atom First.Image First.Labels Aligned.Common

variable {α β : Type} {Γ : Context α} {Δ : Context β}
    {M : α → Model} {s t : ∀ a, List (M a).v.G}

namespace Tagged

variable (h : Tagged Γ M s) (o : Operations Γ M)
include h o

theorem letters : Tagged Γ M (fun a => Sift.letters (s a)) := by
  constructor
  · apply Word.congr (h.perms.letters o.degree)
    intro a
    simp only [Sift.letters, List.map_append, List.map_map, Function.comp_def, map_inv]
  · let m := fun a => (s a).length
    have inv := (o.liftFin m).inv (fun z => (s z.1).get z.2) h.entries
    have tail := tags_map (M := M) s (fun _ y => y⁻¹) h.count inv
    apply (h.tags.append tail).congr
    intro a
    simp only [Sift.letters, Model.tags, List.map_append, Aligned.Common.fields, List.flatMap_append]

theorem expanded (ht : Tagged Γ M t) :
    Tagged Γ M (fun a => Sift.expand (s a) (t a)) := by
  refine ⟨Probe.expanded (fun a => (M a).v) s t o.degree h.perms ht.perms, ?_⟩
  let l := fun a => Sift.letters (s a)
  let m := fun a => (t a).length
  let n := fun z : Σ a, Fin (m a) => (l z.1).length
  have hl := (h.letters o).liftFin m
  have hp := ((o.liftFin m).liftFin n).mul (fun z => (t z.1.1).get z.1.2)
    (fun z => (l z.1.1).get z.2) (ht.entries.liftFin n) hl.entries
  have rows := tags_map (M := fun z : Σ a, Fin (m a) => M z.1) (fun z => l z.1)
    (fun z g => (t z.1).get z.2 * g) hl.count hp
  have all := tags_join (M := M) t (fun a r => (l a).map (r * ·)) ht.count rows
  apply (ht.tags.append all).congr
  intro a
  simp only [Sift.expand, l, Model.tags, List.map_append, Aligned.Common.fields, List.flatMap_append]

variable (x : ∀ a, (M a).v.X) (hx : Num Γ (fun a => ((M a).v.e (x a)).val))
include hx

theorem pruned : Tagged Γ M (fun a => Sift.prune (M a).v.D.ρ (x a) (s a)) := by
  let v := fun a => (M a).v
  let n := fun a => (s a).length
  have val := Probe.move (fun z : Σ a, Fin (n a) => v z.1) (fun z => x z.1)
    (fun z => (s z.1).get z.2) (o.degree.liftFin n) (hx.liftFin n)
    (Probe.read v s o.degree h.perms)
  refine h.subset o ?_ (fun a => (Sift.prune_sublist _ _ _).subset)
  refine Probe.prune v s (X := fun a => (v a).X) (fun a => (v a).D.ρ) x
    (fun a g => ((v a).e ((v a).D.ρ.act (x a) g)).val) ?_ o.degree h.perms val
  intro a g r
  simp only [Fin.val_inj, Equiv.apply_eq_iff_eq]

theorem orbit : Tagged Γ M (fun a => Sift.orbitReps (M a).v.D.ρ (x a) (s a)) := by
  let l := fun a i => Sift.stages (M a).v.D.ρ (x a) (s a) i
  let w := fun a i => (M a).pack (l a i)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  have n := o.degree.congr (n := fun a => Fintype.card (M a).v.X) (fun a => (M a).v.size.symm)
  apply Tagged.read
  refine Word.iterate (v := w) (one o).pack n ?_ (o.room n) ?_
  · have old : Tagged Δ (fun z => M z.1) (fun z => l z.1 z.2) := read (Word.input Δ none)
    have ops := o.pull (Δ := Δ) Prod.fst some (fun _ _ => rfl)
    have gens := h.pull (Δ := Δ) Prod.fst some (fun _ _ => rfl)
    have hpoint := hx.pull (Δ := Δ) Prod.fst some (fun _ _ => rfl)
    exact ((gens.expanded ops old).pruned ops (fun z => x z.1) hpoint).pack
  · intro a i _
    exact (M a).pack_bound _ _ ((Sift.reached_card _ _ _ _).symm.le.trans
      (Finset.card_le_univ _))

end Tagged

end GI.RAM.Quartic.Evaluate
