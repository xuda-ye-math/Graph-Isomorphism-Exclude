module

public import Isomorphism.LogSquared.FrameRAM.Channel

@[expose] public section

/-! # Normalize the section and recover every element of a solution coset -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.ShortRead GI.Service GI.FiniteAlgebra.Dispatch
namespace Channel
namespace Read
variable {u : α → Channel} (h : Read Γ u)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Read Δ (u ∘ e) :=
  ⟨h.m.weaken inc,h.n.weaken inc,h.src.weaken inc,h.dst.weaken inc⟩

theorem generators : PermList Γ (fun i => (u i).seeds.entries.map (u i).q) :=
  Word.congr (h.dst.compressed h.n) fun i =>
    congrArg (Codec.permutation (u i).n).list.put (u i).seed_map.symm

theorem sectionAt (y : ∀ i, (u i).H) (hy : Scan.Table Γ (fun i => (u i).q (y i))) :
    Scan.Table Γ (fun i => (u i).p ((u i).sectionAt (y i))) := by
  have w := Pullback.preimage (fun i => (u i).p) (fun i => (u i).q)
    (fun i => (u i).hp) (fun i => (u i).hq) (fun i => (u i).f)
    (fun i => (u i).s.entries) h.m h.n h.src h.dst y hy
  have d := hy.distance_num (Summand.Assembly.neutralImage (fun i => (u i).q) h.n) h.n
  apply (Word.iteEq d (Num.const Γ 0)
    (Summand.Assembly.neutralImage (fun i => (u i).p) h.m) w).congr
  intro i
  simp only [Scan.distance_eq,(u i).hq.eq_iff,Channel.sectionAt]
  split <;> rfl

theorem restore (r : ∀ i, Option (GeneratorCoset (u i).H))
    (hr : Word Γ (fun i => Pullback.reply (u i).q (r i))) :
    Word Γ (fun i => Pullback.reply (u i).p ((u i).back (r i))) := by
  let p := fun i => (u i).p
  let q := fun i => (u i).q
  let s := fun i => (u i).s.entries
  let c := fun i => (r i).getD ⟨[],1⟩
  have z := Pullback.pull p q (fun i => (u i).hp) (fun i => (u i).hq)
    (fun i => (u i).f) (fun i => ⟨s i,1⟩) c h.m h.n
    (Sheet.topWord p s h.m h.src)
    (Sheet.topWord (fun i => (u i).both) s h.n h.dst)
    (Pullback.content q r h.n hr)
  apply (hr.iteTop ((Word.bit Γ true).append z) (Word.bit Γ false)).congr
  intro i
  dsimp only [c]
  cases r i <;> rfl

end Read
end Channel

end Node

end GI.LogSquared.FrameRAM
end
