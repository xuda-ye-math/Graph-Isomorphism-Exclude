module

public import GIE.Triples.Store

@[expose] public section

/-! # Evaluating each joint multiplicity and signature coordinate -/

noncomputable section
namespace GIE.Triples

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport
open GIE.Wire GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
open GIE.Labels GIE.Closure GIE.Boundary GIE.Pieces

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
variable {A : ∀ i, Cut (n i)} {c : ∀ i, Dye (n i)} {w v : ∀ i, Site (n i)} {j : α → ℕ}

theorem initial_num (a : Cut.Known Γ A) (s : At Γ w) (r : Num Γ j) :
    Num Γ (fun i => initial (A i) (w i) (j i)) := by
  let x i := (w i).1
  let y i := (w i).2.1
  let z i := (w i).2.2
  have u := ((a.rest.get (x := x) s.x).both
    ((a.rest.get (x := y) s.y).both (a.rest.get (x := z) s.z))).neg
  exact r.iteEq (.const _ 0) u
    (r.iteEq (.const _ 1) (Truth.same (x := x) (y := y) s.x s.y)
    (r.iteEq (.const _ 2) (Truth.same (x := x) (y := z) s.x s.z)
    (r.iteEq (.const _ 3) (Truth.same (x := y) (y := z) s.y s.z)
    (r.iteEq (.const _ 4) (a.edge.get (x := x) (y := y) s.x s.y)
    (r.iteEq (.const _ 5) (a.edge.get (x := x) (y := z) s.x s.z)
      (a.edge.get (x := y) (y := z) s.y s.z))))))

theorem freq_num {u v r : α → ℕ} (a : Cut.Known Γ A) (h : Look Γ c) (s : At Γ w)
    (hu : Num Γ u) (hv : Num Γ v) (hr : Num Γ r) :
    Num Γ (fun i => freq (A i) (c i) (w i) (u i) (v i) (r i)) := by
  apply Truth.count a.order (F := fun i z => (A i).rest z ∧
    c i (z,(w i).2.1,(w i).2.2) = u i ∧ c i ((w i).1,z,(w i).2.2) = v i ∧
    c i ((w i).1,(w i).2.1,z) = r i)
  have f := Num.finIndex Γ n
  have t := s.lift n
  have g := h.lift n
  have d := a.order.liftFin n
  have r₁ := g.get (n := Arrays.next n) (w := fun z : Pos n => (z.2,(w z.1).2.1,(w z.1).2.2)) d ⟨f,t.y,t.z⟩
  have r₂ := g.get (n := Arrays.next n) (w := fun z : Pos n => ((w z.1).1,z.2,(w z.1).2.2)) d ⟨t.x,f,t.z⟩
  have r₃ := g.get (n := Arrays.next n) (w := fun z : Pos n => ((w z.1).1,(w z.1).2.1,z.2)) d ⟨t.x,t.y,f⟩
  exact ((a.rest.lift n).get (x := Sigma.snd) f).both
    ((Truth.num r₁ (hu.liftFin n)).both
      ((Truth.num r₂ (hv.liftFin n)).both (Truth.num r₃ (hr.liftFin n))))

structure Probe (Γ : Context α) {n : α → ℕ} (A : ∀ i, Cut (n i)) (j : α → ℕ)
    (c : ∀ i, Dye (n i)) (w : ∀ i, Site (n i)) : Prop where
  known : Cut.Known Γ A
  stage : Num Γ j
  look : Look Γ c
  site : At Γ w

theorem Probe.lift (h : Probe Γ A j c w) (m : α → ℕ) :
    Probe (Γ.bindFin m) (fun z => A z.1) (fun z => j z.1) (fun z => c z.1) (fun z => w z.1) :=
  ⟨h.known.lift m,h.stage.liftFin m,h.look.lift m,h.site.lift m⟩

theorem Probe.read (h : Probe Γ A j c w) (r : Num Γ m) :
    Num Γ (fun i => key (A i) (j i) (c i) (w i) (m i)) := by
  have b := width_num h.known.order
  have z := r.sub (.const _ 1)
  have f := freq_num h.known h.look h.site
    (Atom.Prime.divide z (b.mul b)) (Radix.mod (Atom.Prime.divide z b) b) (Radix.mod z b)
  exact h.stage.iteEq (.const _ 0) (initial_num h.known h.site r) (r.iteEq (.const _ 0)
    (h.look.get h.known.order h.site) (h.known.order.sub f))

end GIE.Triples
