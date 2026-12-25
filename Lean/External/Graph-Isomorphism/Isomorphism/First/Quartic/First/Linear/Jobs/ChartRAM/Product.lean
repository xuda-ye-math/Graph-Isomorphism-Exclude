module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Selected
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Heavy.Output

@[expose] public section

/-!
# Combining lists across chart rows

Each row is treated at its original position, including repetitions.
Clipping uses its first-occurrence row number. Concatenating in input
order and retaining the invisible prefix gives the exact product list.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service

variable {α β : Type} {Γ : Context α} {X : α → Query}


namespace Data

variable (h : Data Γ X) (hs : ∀ a, (X a).MaskSpec)
include h hs

set_option maxHeartbeats 900000 in
theorem combine (l : ∀ a, (X a).I → List (X a).C.top.ker)
    (hl : PermList (Γ.bindFin fun a => (X a).C.rows.length)
      (fun z => (l z.1 ((X z.1).C.rows.get z.2)).map (X z.1).kernelAction)) :
    PermList Γ (fun a => ((X a).C.combine (l a)).map (X a).cover) := by
  let s := fun a => (X a).C.rows
  let u := h.liftFin fun a => (s a).length
  have hx := u.clip_list (fun z => hs z.1) (fun z => l z.1 ((s z.1).get z.2))
    (fun z => (X z.1).C.top.ker.subtype) hl
    (fun z => Direct.singleton ((s z.1).get z.2))
    (u.singleton (fun z => (s z.1).get z.2) h.row_index)
  have hy := Atom.Probe.collect (l := s)
    (fun a i => (l a i).map fun t =>
      (X a).cover ((X a).C.clip (Direct.singleton i) t.val)) h.rowCount hx
  apply Word.congr (PermList.append h.invisible hy)
  intro a
  dsimp only [s,Cover.Chart.combine,Cover.Chart.part]
  rw [List.map_append,List.map_flatMap]
  simp only [Cover.Chart.part,List.map_map,Function.comp_def,Query.invisible]

variable [∀ a, DecidableEq (X a).H]

theorem localList (i : ∀ a, (X a).I) (hi : Num Γ (fun a => (X a).code (i a))) :
    PermList Γ (fun a => ((X a).C.localList (i a)).map (X a).kernelAction) := by
  let v := fun a => (X a).onKernel (hs a)
  let s := fun a => (X a).C.kernel
  let t := fun a => (X a).C.denominator (i a)
  let hg := fun a => (X a).C.kernel_generated
  let A := fun a => GI.Abelian.Heavy.Compute.base (v a).D (s a) (hg a) (t a)
  have ha := Heavy.base v s hg h.degree h.kernel t (h.denominator hs i hi)
  exact Heavy.output v s hg h.degree h.kernel A ha

theorem residual :
    PermList Γ (fun a => (X a).C.residual.map (X a).cover) :=
  h.combine hs (fun a => (X a).C.localList)
    ((h.liftFin fun a => (X a).C.rows.length).localList (fun z => hs z.1)
      (fun z => (X z.1).C.rows.get z.2) h.row_index)

end Data
end GI.Quartic.Large.Linear.Jobs.ChartRAM

