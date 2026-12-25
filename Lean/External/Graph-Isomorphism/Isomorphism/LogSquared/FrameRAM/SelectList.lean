module

public import Isomorphism.LogSquared.FrameRAM.SelectPower

@[expose] public section

/-! # Read the actual ordered Sylow generating list -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.Position GI.Position.Equalizer GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM
open GI.RAM.QuarticProjection.Listed

namespace LocalSylow

variable {a : α → Input}

namespace Readable
variable (h : Readable Γ a)
include h

theorem pgens : PermList Γ (fun i => (Selection.Scan.pgens (a i).p (a i).xs).map (a i).u) := by
  let n := fun i => (a i).xs.length
  let w := fun i j => (Codec.permutation (a i).n).list.put
    (((a i).state j).map (a i).u)
  let Δ := (Γ.bindFin n).adjoin (fun z => w z.1 z.2.val)
  have H : Readable Δ (fun z => a z.1) :=
    ⟨h.degree.pull Sigma.fst (fun i => some (some i)) (fun _ _ => rfl),
     h.size.pull Sigma.fst (fun i => some (some i)) (fun _ _ => rfl),
     h.prime.pull Sigma.fst (fun i => some (some i)) (fun _ _ => rfl),
     Word.pull h.source Sigma.fst (fun i => some (some i)) (fun _ _ => rfl)⟩
  have hj : Num Δ (fun z => z.2.val) := (Num.finIndex Γ n).pull id some (fun _ _ => rfl)
  have old : PermList Δ (fun z => ((a z.1).state z.2.val).map (a z.1).u) :=
    Word.input Δ none
  have out : PermList Γ (fun i => ((a i).state (n i)).map (a i).u) := by
    refine Word.iterateFin (v := w) (PermList.empty (fun i => (a i).n)) h.count
      (H.step Sigma.snd hj old) (Atom.Probe.space_num h.degree h.count) ?_
    intro i j _
    apply Atom.Probe.list_size
    rw [List.length_map]
    exact (a i).bound _
  exact Word.congr out (fun i => by simp only [Input.state,n,List.take_length])

end Readable
end LocalSylow

end GI.LogSquared.FrameRAM
end
