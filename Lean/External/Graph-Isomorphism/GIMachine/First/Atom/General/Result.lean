module

public import GIMachine.First.Atom.General.Driver.Result
public import GIMachine.First.Atom.General.Step
public import GIMachine.First.Atom.General.Node

@[expose] public section

/-!
# Uniform atom search in every strict section

The quotient algorithm works for any selector computed on its
terminal faithful action. The input contains two visible generator
lists, their degree and the selector parameter. Specializing to the
faithful atom uses parameter zero and allows any strict lower node.
-/

namespace GI.RAM.First.Atom

namespace General

open Formula Image

theorem evaluate {C : Selector} {α : Type} {Γ : Context α} (x : α → Task C)
    (hn : Num Γ (fun a => (x a).q.v.n))
    (hs : PermList Γ (fun a => (x a).q.s.map (x a).q.v.act))
    (ht : PermList Γ (fun a => (x a).q.t.map (x a).q.v.act))
    (hd : Num Γ (fun a => (x a).d)) :
    Scan.Table Γ (fun a => (x a).q.v.act (x a).z) :=
  machine Task.next (@Task.step C) Task.next_size x hn hs ht hd

theorem select : Selecting := by
  intro C α Γ v s hs T g nt φ hφ t ht d y hy hn hg hu hd
  let E := fun a => (v a).D.expose (s a) (hs a) (φ a) (hφ a) (t a) (ht a)
  let x : α → Task C := fun a =>
    { q := Query.start (v a) (s a) (hs a) (φ a) (hφ a) (t a) (ht a)
      d := d a
      z := (E a).lift (y a)
      ok := ⟨y a,hy a,rfl⟩ }
  exact evaluate x hn hg hu hd

end General

theorem generalFinder : GeneralFinder := General.finder General.select

end GI.RAM.First.Atom
