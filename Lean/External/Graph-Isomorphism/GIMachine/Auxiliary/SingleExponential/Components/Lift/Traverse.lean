module

public import GIMachine.Auxiliary.SingleExponential.Components.Lift.Tagged

@[expose] public section

/-!
# Lifted traversal of a point orbit

One round appends all one-letter products, projects the result to
perform pruning, and retrieves each survivor's first actual lift.
The retained list has at most one entry per point.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Components.Lift

open Formula First First.Atom First.Image First.Labels Quartic Quartic.Aligned.Common

variable {α β : Type} {Γ : Context α} {Δ : Context β}
    {M : α → Model} {s t : ∀ a, List (M a).E}

namespace Tagged

variable (h : Tagged Γ M s) (o : Operations Γ M)
include h o

theorem letters : Tagged Γ M (fun a => Sift.letters (s a)) := by
  constructor
  · apply Word.congr (h.labels.letters o.degree)
    intro a
    simp only [Sift.letters,List.map_append,List.map_map,Function.comp_def,map_inv]
  · let m := fun a => (s a).length
    have inv := (o.liftFin m).inv (fun z => (s z.1).get z.2) h.entries
    have tail := tags_map (M := M) s (fun _ y => y⁻¹) h.count inv
    apply (h.tags.append tail).congr
    intro a
    simp only [Sift.letters,Model.tags,List.map_append,Aligned.Common.fields,List.flatMap_append]

theorem expanded (ht : Tagged Γ M t) :
    Tagged Γ M (fun a => Sift.expand (s a) (t a)) := by
  constructor
  · apply Word.congr (Probe.expand o.degree h.labels ht.labels)
    intro a
    simp only [Sift.expand,Sift.letters,List.map_append,List.flatMap_map,List.map_flatMap,
      List.map_map,Function.comp_def,map_mul,map_inv]
  · let l := fun a => Sift.letters (s a)
    let m := fun a => (t a).length
    let n := fun z : Σ a, Fin (m a) => (l z.1).length
    have hl := (h.letters o).liftFin m
    have hp := ((o.liftFin m).liftFin n).mul (fun z => (t z.1.1).get z.1.2)
      (fun z => (l z.1.1).get z.2) (ht.entries.liftFin n) hl.entries
    have rows := tags_map (M := M ∘ Sigma.fst) (fun z : Σ a, Fin (m a) => l z.1)
      (fun z g => (t z.1).get z.2 * g) hl.count hp
    have all := tags_join (M := M) t (fun a r => (l a).map (r * ·)) ht.count rows
    apply (ht.tags.append all).congr
    intro a
    simp only [Sift.expand,l,Model.tags,List.map_append,Aligned.Common.fields,List.flatMap_append]

variable (x : ∀ a, (M a).v.X) (hx : Num Γ (fun a => ((M a).v.e (x a)).val))
include hx

theorem pruned : Tagged Γ M (fun a => (M a).prune (s a) (x a)) := by
  let v := fun a => (M a).v
  let l := fun a => (M a).project (s a)
  let n := fun a => (l a).length
  have val := Probe.move (fun z : Σ a, Fin (n a) => v z.1) (fun z => x z.1)
    (fun z => (l z.1).get z.2) (o.degree.liftFin n) (hx.liftFin n)
    (Probe.read v l o.degree h.projected)
  refine h.select o _ ?_ (fun _ => (Sift.prune_sublist _ _ _).subset)
  refine Probe.prune v l (X := fun a => (v a).X) (fun a => (v a).D.ρ) x
    (fun a g => ((v a).e ((v a).D.ρ.act (x a) g)).val) ?_ o.degree h.projected val
  intro a g r
  simp only [Fin.val_inj,Equiv.apply_eq_iff_eq]

theorem orbit : Tagged Γ M (fun a => (M a).orbit (s a) (x a)) := by
  let l := fun a i => (M a).stages (s a) (x a) i
  let w := fun a i => (M a).pack (l a i)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  let inc : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
  have n := o.degree.congr (n := fun a => Fintype.card (M a).v.X) (fun a => (M a).v.size.symm)
  apply Tagged.read
  refine Word.iterate (v := w) (one o).pack n ?_ (o.room n) ?_
  · have old : Tagged Δ (M ∘ Prod.fst) (fun z => l z.1 z.2) := read (Word.input Δ none)
    have ops := o.weaken inc
    exact (((h.weaken inc).expanded ops old).pruned ops (fun z => x z.1) (hx.weaken inc)).pack
  · intro a i _
    apply (M a).pack_bound
    have len := congrArg List.length ((M a).stage (s a) (x a) i)
    rw [Model.project,List.length_map] at len
    exact len.le.trans ((Sift.reached_card _ _ _ _).symm.le.trans (Finset.card_le_univ _))

end Tagged
end GI.RAM.Auxiliary.SingleExponential.Components.Lift
