module

public import GIMachine.Quartic.Affine.Height.Controls.Twist

@[expose] public section

/-!
# Ordered point constraints for inner conjugacy

Read one source transversal for each starting point. The two image
lists come from the same ordered representatives, even when two
representatives have equal projected values. Traverse the two target
points in product order, emitting one row for each successful search.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Height.Controls

open Formula Image GI.Height.Compute

variable {α : Type} {Γ : Context α}

theorem mapped {B : α → Type} (w : α → Atom.View) (l : ∀ a, List (B a))
    (p : ∀ a, B a → (w a).G) (hp : PermList Γ (fun a => (l a).map
      (fun x => (w a).act (p a x)))) :
    Shown Γ w (fun a => (l a).map (p a)) := by
  apply Word.congr hp
  intro a
  simp only [List.map_map,Function.comp_def]

section Coordinates

variable {G T X : Type} [Group G] [Group T] [Fintype X] [DecidableEq X]
    (p q : G →* T) (s : List G) (D : GI.Service.Domain T X) (x z : X)

private theorem left :
    ((Sift.orbitReps (D.ρ.comap p) x s).map p).map (D.ρ.act x) =
      (Orbit.constraints p q s D x z).map Prod.fst := by
  simp only [Orbit.constraints,List.map_map,Function.comp_def]

private theorem right :
    ((Sift.orbitReps (D.ρ.comap p) x s).map q).map (D.ρ.act z) =
      (Orbit.constraints p q s D x z).map Prod.snd := by
  simp only [Orbit.constraints,List.map_map,Function.comp_def]

end Coordinates

variable (v : α → Atom.View) (F : ∀ a, Subgroup (v a).G) [∀ a, (F a).Normal]
    (s : ∀ a, List (F a)) (hs : ∀ a, listGroup (s a) = ⊤)
    (y : ∀ a, MapAt ((v a).restrict (F a))) (hn : Num Γ (fun a => (v a).n))
    (hsrc : Shown Γ (fun a => (v a).restrict (F a)) s)
    (hy : Known Γ (fun a => (v a).restrict (F a)) s y)
    (g : ∀ a, (v a).G) (hg : Scan.Table Γ (fun a => (v a).act (g a)))

include hs hn hsrc hy hg

set_option maxHeartbeats 600000 in
theorem trial (x z : ∀ a, (y a).X)
    (hx : Num Γ (fun a => ((target (y a)).e (x a)).val))
    (hz : Num Γ (fun a => ((target (y a)).e (z a)).val)) :
    Shown Γ (fun a => target (y a)) (fun a =>
      ((y a).domain.seek (Orbit.constraints (y a).p (Extension.twist (y a).p (g a))
        (s a) (y a).domain (x a) (z a)) ((s a).map (y a).p) 1).toList) := by
  let w := fun a => target (y a)
  let p := fun a => (y a).p
  let q := fun a => Extension.twist (y a).p (g a)
  let r := fun a => Sift.orbitReps ((y a).domain.ρ.comap (p a)) (x a) (s a)
  let c := fun a => Orbit.constraints (p a) (q a) (s a) (y a).domain (x a) (z a)
  have hr := orbit (fun a => (v a).restrict (F a)) s hs y hn hsrc hy x hx
  have hp := mapped w r (fun a => p a) (hy.transfer hs hn hsrc r hr)
  have hq := mapped w r (fun a => q a) (twisted v F s hs y hn hsrc hy g hg r hr)
  refine Atom.Probe.seek w (fun a => (s a).map (p a)) (fun _ => 1) c hy.degree
    (mapped w s (fun a => p a) hy.images) ?_ ?_ ?_
  · apply Word.congr (Scan.Table.identity hy.degree)
    intro a
    exact congrArg (Codec.permutation (w a).n).put (map_one (w a).act).symm
  · apply Word.congr (Atom.Probe.images w (fun a => (r a).map (p a)) x hy.degree hp hx)
    intro a
    exact congrArg (fun l : List (y a).X => Codec.nat.list.put (l.map fun t => ((w a).e t).val))
      (left (p a) (q a) (s a) (y a).domain (x a) (z a))
  · apply Word.congr (Atom.Probe.images w (fun a => (r a).map (q a)) z hy.degree hq hz)
    intro a
    exact congrArg (fun l : List (y a).X => Codec.nat.list.put (l.map fun t => ((w a).e t).val))
      (right (p a) (q a) (s a) (y a).domain (x a) (z a))

set_option maxHeartbeats 600000 in
theorem candidates :
    Shown Γ (fun a => target (y a)) (fun a => Orbit.candidates (y a).p
      (Extension.twist (y a).p (g a)) (s a) (y a).domain) := by
  let w := fun a => target (y a)
  let l := fun a => (y a).domain.points
  let k := fun a => (l a).length
  let j := fun z : Σ a, Fin (k a) => k z.1
  let u := fun z : Σ a, Fin (k a) => (l z.1).get z.2
  let f := fun a x z => ((y a).domain.seek
    (Orbit.constraints (y a).p (Extension.twist (y a).p (g a))
      (s a) (y a).domain x z) ((s a).map (y a).p) 1).toList.map (w a).act
  have hl := Atom.Probe.points_length w hy.degree
  have hall := Atom.Pointwise.all_points w hy.degree
  have hx := Atom.Pointwise.get_num (fun z : Σ a, Fin (k a) => w z.1)
    (fun z => l z.1) Sigma.snd (hall.liftFin k) (Num.finIndex Γ k)
  have hz := Atom.Pointwise.get_num (fun z : Σ a, Fin (j a) => w z.1.1)
    (fun z => l z.1.1) Sigma.snd ((hall.liftFin k).liftFin j)
    (Num.finIndex (Γ.bindFin k) j)
  have step := trial (Γ := (Γ.bindFin k).bindFin j) (fun z => v z.1.1) (fun z => F z.1.1)
    (fun z => s z.1.1) (fun z => hs z.1.1) (fun z => y z.1.1)
    ((hn.liftFin k).liftFin j) ((hsrc.liftFin k).liftFin j)
    ((hy.liftFin k).liftFin j) (fun z => g z.1.1) ((hg.liftFin k).liftFin j)
    (fun z => u z.1) (fun z => (l z.1.1).get z.2) (hx.liftFin j) hz
  have row := Atom.Probe.collect (l := fun z : Σ a, Fin (k a) => l z.1)
    (fun z => f z.1 (u z)) (hl.liftFin k) step
  apply Word.congr (Atom.Probe.collect (l := l) (fun a x => (l a).flatMap (f a x)) hl row)
  intro a
  simp only [Orbit.candidates,List.filterMap_eq_flatMap_toList,List.map_flatMap,
    SProd.sprod,List.product,List.flatMap_assoc,List.flatMap_map,f,w,l]
  rfl

end GI.RAM.First.Quartic.Inflation.Affine.Height.Controls
