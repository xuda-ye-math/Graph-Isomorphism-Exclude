module

public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Radical.Order
public import GIMachine.First.Atom.Pointwise.Domain
public import GIMachine.First.Affine.Chart.Seed.Stages
public import GIMachine.First.Image.Locate

@[expose] public section

/-!
# The induced permutations on the ordered orbit
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Service GI.Vector.Homogeneous.Split GI.Vector.Homogeneous.Terminal

namespace Orbit

open GI.RAM.First.Affine.Chart

variable {α : Type} {Γ : Context α} {v : α → Atom.View} {o : ∀ i, Roster (v i)}

structure Given (Γ : Context α) {v : α → Atom.View} (o : ∀ i, Roster (v i)) : Prop where
  degree : Num Γ (fun i => (v i).n)
  reps : PermList Γ (fun i => (o i).l.map (v i).act)
  compare : Seed.Matches Γ (fun i => (o i).ρ) (fun i => (o i).x) (fun i => (v i).act)

namespace Given

variable (h : Given Γ o)

include h

theorem liftFin (n : α → ℕ) :
    Given (Γ.bindFin n) (v := fun z => v z.1) (fun z => o z.1) := by
  refine ⟨h.degree.liftFin n,h.reps.liftFin n,?_⟩
  intro β Δ e r he g w hg hw
  exact h.compare Δ (fun i => (e i).1) (fun j => r (some j))
    (fun j i => he (some j) i) g w hg hw

theorem count : Num Γ (fun i => (o i).m) :=
  Atom.Probe.length v (fun i => (o i).l) h.reps

theorem atIndex (g : ∀ i, (v i).G) (hg : Scan.Table Γ (fun i => (v i).act (g i)))
    (j : ∀ i, Fin (o i).m) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => ((o i).induced (g i) (j i)).val) := by
  let m := fun i => (o i).m
  let f := fun i => (o i).l.get (j i) * (g i)⁻¹
  have rep := Atom.Probe.get (l := fun i => (o i).l) (f := fun i => (v i).act)
    h.reps h.degree (i := j) hj
  have hs : Scan.Table Γ (fun i => (v i).act (f i)) := by
    apply Word.congr (rep.mul (hg.inv h.degree) h.degree)
    intro i
    simp only [f,map_mul,map_inv]
  have hw := h.compare (Γ.bindFin m) Sigma.fst some (fun _ _ => rfl)
    (fun z => f z.1) (fun z => (o z.1).l.get z.2) (hs.liftFin m)
    (Atom.Probe.read v (fun i => (o i).l) h.degree h.reps)
  apply Image.firstFin h.count (p := fun i k =>
    (o i).ρ.act (o i).x (f i) = (o i).ρ.act (o i).x ((o i).l.get k)) hw
  · intro i
    exact ((o i).index_iff (g i) (j i) _).mpr rfl
  intro i k hlt he
  exact (ne_of_lt hlt) (congrArg Fin.val (((o i).index_iff (g i) (j i) k).mp he).symm)

theorem table (g : ∀ i, (v i).G) (hg : Scan.Table Γ (fun i => (v i).act (g i))) :
    Scan.Table Γ (fun i => (o i).induced (g i)) := by
  let m := fun i => (o i).m
  apply Scan.table h.count
  exact (h.liftFin m).atIndex (fun z => g z.1) (hg.liftFin m) Sigma.snd (Num.finIndex Γ m)

theorem images (l : ∀ i, List (v i).G) (hl : PermList Γ (fun i => (l i).map (v i).act)) :
    PermList Γ (fun i => (l i).map (o i).induced) := by
  let n := fun i => (l i).length
  apply Atom.Probe.mapTables (l := l) (fun i => (o i).induced) (Atom.Probe.length v l hl)
  exact (h.liftFin n).table (fun z => (l z.1).get z.2) (Atom.Probe.read v l h.degree hl)

theorem kernel (l : ∀ i, List (v i).G) (hl : PermList Γ (fun i => (l i).map (v i).act)) :
    PermList Γ (fun i => ((v i).D.ρ.kernelList (o i).ρ (v i).D.points
      ((o i).l.map ((o i).ρ.act (o i).x)) (l i)).map (v i).act) :=
  Atom.Pointwise.kernelList v l (Y := fun i => (o i).Y) (fun i => (o i).ρ)
    (fun i => (o i).number) (fun i => (o i).l.map ((o i).ρ.act (o i).x))
    (fun i => (o i).order) h.degree hl h.count (h.images l hl)

end Given
end Orbit

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical
