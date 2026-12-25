module

public import GIMachine.First.Atom.Probe.Unpack
public import GIMachine.First.Atom.Probe.Pair
public import GIMachine.First.Atom.Probe.Regular.Find

@[expose] public section

/-!
# Probing a pair in a primitive action

The representative order, the internal centralizer search and the first
successful test agree with the service definitions, including the case
where the search returns no element.
-/

noncomputable section

namespace GI.RAM.First.Atom.Probe

open Formula Image

variable {α : Type} {Γ : Context α} (v : α → View) (s : ∀ a, List (v a).G)
    (x y : ∀ a, (v a).X)
    (htop : ∀ a, listGroup (s a) = ⊤) (hp : ∀ a, (v a).D.ρ.Primitive)
    (hn : Num Γ (fun a => (v a).n)) (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hx : Num Γ (fun a => ((v a).e (x a)).val))
    (hy : Num Γ (fun a => ((v a).e (y a)).val))

include htop hp hn hs hx hy

theorem centralList :
    PermList Γ (fun a => ((v a).D.centralList (s a) (x a) (y a)).map (v a).act) := by
  let r := fun a => (v a).D.pairReps (s a) (x a) (y a)
  let t := fun a => (v a).D.pairList (s a) (x a) (y a)
  let k := fun a => (r a).length
  let c := fun a => Fintype.card (v a).X ^ 3
  let w := fun z : Σ a, Fin (k a) => v z.1
  let g := fun z : Σ a, Fin (k a) => (r z.1).get z.2
  let answer := fun a u => (v a).D.centralize (t a) u
  have hc : Num Γ c := by
    apply ((hn.mul hn).mul hn).congr
    intro a
    rw [show c a = Fintype.card (v a).X ^ 3 from rfl, (v a).size, pow_succ, pow_two]
  have hr := pairReps v s x y hn hs hx hy
  have ht := pairList v s x y hn hs hx hy
  have hz := centralizeSaved w (fun z => t z.1) g (hn.liftFin k)
    (ht.liftFin k) (read v r hn hr)
  have row := unpack w (fun z => answer z.1 (g z)) (fun z => c z.1)
    (hn.liftFin k) hz (hc.liftFin k)
    (fun z => subgroup_size (w z) (s z.1) (x z.1) (y z.1) (g z) (htop z.1) (hp z.1))
  apply Word.congr (collect (l := r) (fun a u =>
    (Service.Domain.unpack (answer a u) (c a)).map (v a).act) (length v r hr) row)
  intro a
  simp only [Service.Domain.centralList, List.map_flatMap, r, t, c, answer]

theorem probe :
    PermList Γ (fun a => ((v a).D.probe (s a) (x a) (y a)).toList.map (v a).act) :=
  Regular.find v s (fun a => (v a).D.centralList (s a) (x a) (y a)) hn hs
    (centralList v s x y htop hp hn hs hx hy)

end GI.RAM.First.Atom.Probe
