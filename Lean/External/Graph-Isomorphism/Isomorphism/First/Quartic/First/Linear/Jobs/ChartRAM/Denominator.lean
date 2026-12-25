module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Lift

@[expose] public section

/-!
# Computing the denominator in the chart kernel

Clipping a generator can produce any representative of its image.
The denominator therefore includes the invisible subgroup in the
second column of the lifted graph. The formula produces exactly the
list passed to the subsequent heavy test, rather than just a list
generating the same subgroup.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service

variable {α β : Type} {Γ : Context α} {X : α → Query}


namespace Data

variable (h : Data Γ X) (hs : ∀ a, (X a).MaskSpec)

include h hs

theorem clip_list {T : α → Type} (l : ∀ a, List (T a)) (f : ∀ a, T a → (X a).H)
    (hl : PermList Γ (fun a => (l a).map fun t => (X a).cover (f a t)))
    (b : ∀ a, (X a).I → Bool) (hb : Word Γ (fun a => (X a).C.rows.map (b a))) :
    PermList Γ (fun a => (l a).map fun t =>
      (X a).cover ((X a).C.clip (b a) (f a t))) := by
  let n := fun a => (l a).length
  let v := fun a t => (X a).cover (f a t)
  apply Atom.Probe.mapTables (l := l)
    (fun a t => (X a).cover ((X a).C.clip (b a) (f a t)))
    (Atom.Probe.count (l := l) (f := v) hl)
  exact (h.liftFin n).clip (fun z => hs z.1) (fun z => b z.1) (hb.liftFin n)
    (fun z => f z.1 ((l z.1).get z.2))
    (Atom.Probe.entries (l := l) (f := v) hl h.degree)

theorem denominator (i : ∀ a, (X a).I) (hi : Num Γ (fun a => (X a).code (i a))) :
    PermList Γ (fun a => ((X a).C.denominator (i a)).map (X a).kernelAction) := by
  let s := fun a => (X a).C.kernel
  let b := fun a => Direct.singleton (i a)
  have hc := h.clip_list hs s (fun a => (X a).C.top.ker.subtype) h.kernel b (h.singleton i hi)
  exact restricted (fun a => (X a).kernelAction) (fun a => (X a).cover) s
    (fun a => (X a).C.invisible) (fun a t => (X a).C.clip (b a) t.val)
    h.kernel h.invisible hc h.degree h.degree
    (fun a => ((X a).C.view.restrict (X a).C.top.ker).faithful)
    (fun a => (X a).C.view.faithful)

end Data
end GI.Quartic.Large.Linear.Jobs.ChartRAM

