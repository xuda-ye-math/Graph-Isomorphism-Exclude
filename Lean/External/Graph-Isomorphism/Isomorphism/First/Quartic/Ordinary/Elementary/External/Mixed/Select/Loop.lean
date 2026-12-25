module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Pass
public import GIMachine.First.Image.Conditional

@[expose] public section

/-!
# A fixed length realization of the solvable subgroup descent

Keep the first solvable list unchanged, then apply the terminal
compression exactly once. Starting with a long uncompressed list is
permitted. Every nontrivial update has length at most the square of
the semantic point degree.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

namespace Scene

variable (a : Scene)

def tick (s : List a.S) : List a.S :=
  if h : a.R.isSolvable s then s
  else a.R.next a.faithful a.d.points a.d.full a.local_bound s h

theorem width_bound (s : List a.S) (k : ℕ) :
    (a.tick^[k] s).length ≤ s.length + a.fuel := by
  induction k with
  | zero => exact Nat.le_add_right _ _
  | succ k ih =>
    rw [Function.iterate_succ_apply',tick]
    split
    · exact ih
    · rename_i h
      have hm := a.R.next_length a.faithful a.d.points a.d.full a.local_bound _ h
      rw [Nat.card_eq_fintype_card] at hm
      exact hm.trans (Nat.le_add_left _ _)

theorem iterate (s : List a.S) (k : ℕ) :
    a.R.descend a.faithful a.d.points a.d.full a.local_bound k s =
      a.R.shorten (a.tick^[k] s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [Domain.descend]
    split
    · rename_i h
      have he : a.tick s = s := by rw [tick,dite_eq_left h]
      rw [Function.iterate_fixed he]
    · rename_i h
      rw [Function.iterate_succ_apply,tick,dite_eq_right h,ih]

end Scene

namespace Known

variable {α : Type} {Γ : Formula.Context α} {x : α → Pass} (h : Known Γ x)
include h

theorem tick (step : Advances) :
    PermList Γ (fun i => ((x i).a.tick (x i).s).map (x i).a.u) := by
  apply cases_word h.test
  · apply Word.congr (h.gens.reindex Subtype.val)
    intro i
    dsimp only [Function.comp_apply]
    rw [Scene.tick,dite_eq_left i.property]
  · let e := @Subtype.val α (fun i => ¬ (x i).soluble)
    apply Word.congr (step (fun i => x (e i)) (fun i => i.property) (h.reindex e))
    intro i
    dsimp only [Function.comp_apply]
    rw [Scene.tick,dite_eq_right i.property]

theorem iterate (step : Advances) (k : α → ℕ) (hk : Num Γ k) :
    PermList Γ (fun i => ((x i).a.tick^[k i] (x i).s).map (x i).a.u) := by
  let v := fun i j => (Codec.permutation (x i).a.n).list.put
    (((x i).a.tick^[j] (x i).s).map (x i).a.u)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  let y := fun z : α × ℕ => Pass.mk (x z.1).a ((x z.1).a.tick^[z.2] (x z.1).s)
  have hy : Known Δ y := ⟨h.scene.pull Prod.fst some (fun _ _ => rfl),Word.input Δ none⟩
  have hs := Atom.Probe.count (l := fun i => (x i).s) (f := fun i => (x i).a.u) h.gens
  refine Word.iterate (v := v) h.gens hk ?_
    (Atom.Probe.space_num h.scene.degree (hs.add h.scene.fuel)) ?_
  · apply Word.congr (hy.tick step)
    intro z
    unfold v
    rw [Function.iterate_succ_apply']
  · intro i j _
    apply Atom.Probe.list_size
    rw [List.length_map]
    exact (x i).a.width_bound _ _

theorem solution (step : Advances) :
    PermList Γ (fun i =>
      ((x i).a.R.solution (x i).a.faithful (x i).a.d.points (x i).a.d.full
        (x i).a.local_bound (x i).s).map (x i).a.u) := by
  simp only [Domain.solution,Scene.iterate]
  exact compact (fun i => (x i).a.R.action) (fun i => (x i).a.R.points)
    (fun i => (x i).a.u) (fun i => (x i).a.R.injective)
    (fun i => (x i).a.R.complete) (fun i => (x i).a.injective)
    h.scene.degree _ (h.iterate step _ h.scene.fuel)

end Known
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

