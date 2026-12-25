module

public import Isomorphism.LogSquared.CoreRAM.Alphabet
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Lifts
public import GIReduce.Abelian.Preliminary.Quartic.Match.First

@[expose] public section

/-!
# Equality classes of the left row kernels

The generators of the left top kernel need not enumerate a full
product of rows. Restrict their clipped action modulo the computed
centralizer and compare the two resulting subgroups. Testing both
inclusions realizes exactly the Boolean equality test of the chart.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

namespace Layer

variable (x : Layer) (M : x.X.Lift)

abbrev kernelAt := Cover.rowKernel x.X.r x.X.C.top M x.X.C.clip
  (x.X.C.computed.action x.X.C) x.X.C.view
abbrev classes := Cover.classes x.X.r x.X.C.top M x.X.C.clip
  (x.X.C.computed.action x.X.C) x.X.C.view
abbrev matched := x.X.C.matchedInput x.X.r M

end Layer

namespace Control

variable {α β : Type} {Γ : Context α} {x : α → Layer} (h : Control Γ x)

include h


variable (M : ∀ i, (x i).X.Lift) (hM : ∀ i, (x i).X.Computed (M i))
include hM


theorem kernelAt (a : ∀ i, (x i).X.I) (ha : Num Γ (fun i => (x i).X.code (a i))) :
    PermList Γ (fun i => ((x i).kernelAt (M i) (a i)).map (x i).X.kernelAction) := by
  let s := fun i => Direct.kernelInput (x i).X.C.top (x i).X.r (M i)
  let b := fun i => Direct.singleton (a i)
  have hk := h.data.kernelInput (fun i => (x i).gen) M hM
  have hc := h.data.clip_list h.mask s (fun i => (x i).X.C.top.ker.subtype) hk b
    (h.data.singleton a ha)
  exact restricted (fun i => (x i).X.kernelAction) (fun i => (x i).X.cover) s
    (fun i => (x i).X.C.computed.action (x i).X.C) (fun i t => (x i).X.C.clip (b i) t.val)
    hk h.action hc h.data.degree h.data.degree
    (fun i => ((x i).X.C.view.restrict (x i).X.C.top.ker).faithful)
    (fun i => (x i).X.C.view.faithful)

theorem equivalent (a b : ∀ i, (x i).X.I) (ha : Num Γ (fun i => (x i).X.code (a i)))
    (hb : Num Γ (fun i => (x i).X.code (b i))) :
    Num Γ (fun i => bit ((x i).classes (M i) (a i) (b i) = true)) := by
  have sa := h.kernelAt M hM a ha
  have sb := h.kernelAt M hM b hb
  apply (bit_and (sb.included sa h.data.degree) (sa.included sb h.data.degree)).congr
  intro i
  have hf : Function.Injective (x i).X.kernelAction :=
    ((x i).X.C.view.restrict (x i).X.C.top.ker).faithful
  rw [listGroup_map,listGroup_map,Subgroup.map_le_map_iff_of_injective hf,
    Subgroup.map_le_map_iff_of_injective hf,← le_antisymm_iff,Layer.classes,Cover.classes,
    Cover.same_iff]

theorem classes (a : ∀ i, (x i).X.I) (ha : Num Γ (fun i => (x i).X.code (a i))) :
    Word Γ (fun i => (x i).X.C.rows.map ((x i).classes (M i) (a i))) := by
  let n := fun i => (x i).X.C.rows.length
  let b := fun z : Σ i, Fin (n i) => (x z.1).X.C.rows.get z.2
  have ht := (h.liftFin n).equivalent (fun z => M z.1) (fun z => hM z.1)
    (fun z => a z.1) b (ha.liftFin n) h.data.row_index
  have he : Word (Γ.bindFin n) (fun z => [(x z.1).classes (M z.1) (a z.1) (b z)]) := by
    apply (Word.iteEq ht (Num.const _ 1) (Word.bit _ true) (Word.bit _ false)).congr
    intro z
    simp only [bit_eq]
    cases (x z.1).classes (M z.1) (a z.1) (b z) <;> simp
  apply (Restrict.flatMap_word (l := fun i => (x i).X.C.rows)
    (f := fun i j => [(x i).classes (M i) (a i) j]) h.data.rowCount he).congr
  intro i
  induction (x i).X.C.rows with
  | nil => rfl
  | cons j l ih => rw [List.flatMap_cons,List.map_cons,ih]; rfl

end Control
end GI.Quartic.Large.Linear.Jobs.ChartRAM

