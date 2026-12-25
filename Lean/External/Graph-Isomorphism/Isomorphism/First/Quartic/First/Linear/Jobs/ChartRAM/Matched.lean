module

public import Isomorphism.LogSquared.CoreRAM.Alphabet
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Classes
public import Isomorphism.First.Alternative.Short.Pullback.Coset

@[expose] public section

/-!
# The first matching input

For each row, clip the left kernel to that row's equivalence class.
The resulting lists follow the original row order and come after the
untouched left generators. The first representative is the identity.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback

namespace Control

variable {α β : Type} {Γ : Context α} {x : α → Layer} (h : Control Γ x)

include h


variable (M : ∀ i, (x i).X.Lift) (hM : ∀ i, (x i).X.Computed (M i))
include hM


theorem matched_generators :
    PermList Γ (fun i => ((x i).matched (M i)).generators.map (x i).X.cover) := by
  let n := fun i => (x i).X.C.rows.length
  let a := fun z : Σ i, Fin (n i) => (x z.1).X.C.rows.get z.2
  let b := fun i => (x i).classes (M i)
  have hl := h.data.leftKernel (fun i => (x i).gen) M hM
  have hb := (h.liftFin n).classes (fun z => M z.1) (fun z => hM z.1) a h.data.row_index
  have hc := (h.data.liftFin n).clip_list (fun z => h.mask z.1) (fun z => (M z.1).kernel)
    (fun _ => id) (hl.liftFin n) (fun z => b z.1 (a z)) hb
  have ht := Atom.Probe.collect (l := fun i => (x i).X.C.rows)
    (fun i j => (M i).kernel.map fun t =>
      (x i).X.cover ((x i).X.C.clip (b i j) t)) h.data.rowCount hc
  apply Word.congr (PermList.append h.data.first ht)
  intro i
  dsimp only [Layer.matched,Cover.Chart.matchedInput,Cover.input,Direct.generators]
  rw [List.map_append,List.map_flatMap]
  simp only [List.map_map,Function.comp_def,Query.first,b,Layer.classes]

theorem matched :
    Word Γ (fun i => coset (x i).X.cover ((x i).matched (M i))) := by
  have hr : Scan.Table Γ (fun i => (x i).X.cover ((x i).matched (M i)).rep) := by
    apply Word.congr (Scan.Table.identity h.data.degree)
    intro i
    change _ = (Codec.permutation (x i).X.n).put ((x i).X.cover 1)
    rw [map_one]
  exact Word.append (h.matched_generators M hM) hr

end Control
end GI.Quartic.Large.Linear.Jobs.ChartRAM

