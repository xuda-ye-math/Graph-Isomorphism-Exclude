module

public import GIMachine.First.Quartic.Projection.Cyclic.Matches

@[expose] public section

/-!
# Reached representatives and the successful pair branches

The Schreier list is shared by every branch of the spread. Only one
numbered representative per branch is filtered. The order of these
representatives determines the output of the later merge.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Cyclic

open GI.Faithful GI.Position.Equalizer
open Formula First First.Affine.Chart First.Image First.Atom

variable {α : Type} {Γ : Context α} {n : α → ℕ}
    {S Y : α → Type} [∀ a, Group (S a)]
    [∀ a, DecidableEq (Y a)] [∀ a, Fintype (Y a)]
    {ρ : ∀ a, RightAction (S a) (Y a)} {x : ∀ a, Y a}
    {u : ∀ a, S a →* Perm (n a)}

theorem transversal (s : ∀ a, List (S a)) (hn : Num Γ n)
    (hy : Num Γ (fun a => Fintype.card (Y a))) (hm : Seed.Matches Γ ρ x u)
    (hs : PermList Γ (fun a => (s a).map (u a))) :
    PermList Γ (fun a => (Sift.orbitReps (ρ a) (x a) (s a)).map (u a)) ∧
    PermList Γ (fun a => (Sift.stabilizerList (ρ a) (x a) (s a)).map (u a)) := by
  have ht := Seed.stages ρ x u s hn hy hs (fun _ => Sift.orbitReps_length _ _ _) hm
  exact ⟨ht, Quartic.LabelScheme.Schreier.list (ρ := ρ) (x := x) (f := u) hm hn
    (fun a => Sift.orbitReps (ρ a) (x a) (s a)) ht s hs⟩

theorem spread_reps (p : ∀ a, GeneratorCoset (S a)) (hn : Num Γ n)
    (ht : PermList Γ (fun a => (Sift.orbitReps (ρ a) (x a) (p a).generators).map (u a)))
    (hp : Scan.Table Γ (fun a => u a (p a).rep)) :
    PermList Γ (fun a => (spread (ρ a) (x a) (p a)).map (fun z => u a z.rep)) := by
  let l := fun a => Sift.orbitReps (ρ a) (x a) (p a).generators
  let k := fun a => (l a).length
  have t := Probe.entries (l := l) (f := fun a => u a) ht hn
  have r := t.mul (hp.liftFin k) (hn.liftFin k)
  apply Word.congr (Probe.mapTables (l := l) (fun a g => u a g * u a (p a).rep)
    (Probe.count (l := l) (f := fun a => u a) ht) r)
  intro a
  simp only [spread,List.map_map,Function.comp_def,map_mul,l]

omit [∀ a, Fintype (Y a)] in
theorem selected (l : ∀ a, List (GeneratorCoset (S a × S a)))
    (hn : Num Γ n) (hm : Seed.Matches Γ ρ x u)
    (hl : PermList Γ (fun a => (l a).map (fun z => Wreath.square (u a) z.rep))) :
    PermList Γ (fun a => ((l a).filter (fun z => decide (sameImage (ρ a) (x a) z.rep))).map
      (fun z => Wreath.square (u a) z.rep)) := by
  let k := fun a => (l a).length
  let f := fun a (z : GeneratorCoset (S a × S a)) => Wreath.square (u a) z.rep
  let Q := fun a (z : GeneratorCoset (S a × S a)) => sameImage (ρ a) (x a) z.rep
  have t := Probe.entries (l := l) (f := f) hl (hn.add hn)
  have h := same_image (ρ := fun z : Σ a, Fin (k a) => ρ z.1) (x := fun z => x z.1)
    (u := fun z => u z.1) (hn.liftFin k)
    (fun {β} => Quartic.LabelScheme.Schreier.lift hm k (β := β))
    (fun z => ((l z.1).get z.2).rep) t
  have keep := Probe.singleIf (p := fun z => Q z.1 ((l z.1).get z.2)) t h
  apply Word.congr (Probe.collect (l := l) (fun a z => if Q a z then [f a z] else [])
    (Probe.count (l := l) (f := f) hl) keep)
  intro a
  simp only [Probe.filter_eq,decide_eq_true_eq,Q,f]

end GI.RAM.QuarticProjection.Cyclic
