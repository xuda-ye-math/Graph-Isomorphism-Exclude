module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryBind
public import Isomorphism.LogSquared.FrameRAM.PassChoice
public import Isomorphism.LogSquared.FrameRAM.PassSpace

@[expose] public section

/-! # A single paid loop on complete transporter cosets in descending order -/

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
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
open GI.RAM.Auxiliary.SingleExponential GI.Service
namespace Primary
namespace Source
variable {w : Route} (s : Source w) {A : Set s.G}
attribute [local instance] finite

def initial (u : A = Set.univ) : Stack.Reply A where
  answer := some ⟨s.seeds.entries,1⟩
  sound := by
    rw [u]
    apply Set.eq_univ_of_forall
    intro g
    change g*1⁻¹ ∈ listGroup s.seeds.entries
    rw [s.seeds.top]
    exact Subgroup.mem_top _
  short := by
    rintro c e
    cases e
    exact s.seeds.short

def packed (r : Option (GeneratorCoset s.G)) (q : answers r = A) : Stack.Reply A := by
  refine ⟨r.map (fun c => ⟨compressGenerators c.generators,c.rep⟩),?_,?_⟩
  · rw [← q]
    cases r with
    | none => rfl
    | some c =>
      change RightSet (listGroup (compressGenerators c.generators)) c.rep =
        RightSet (listGroup c.generators) c.rep
      rw [listGroup_compressGenerators]
  intro c hc
  obtain ⟨g,_,rfl⟩ := Option.map_eq_some_iff.mp hc
  exact (compressWith_order groupMember_spec g.generators).trans (Subgroup.card_le_card_group _)

end Source

variable {w : α → Route} {s : ∀ i, Source (w i)}

theorem Answer.short {A : ∀ i, Set (s i).G} (h : Answer Γ s A) (k : Shown Γ s) :
    ∃ r : ∀ i, Stack.Reply (A i),
      Word Γ (fun i => Solvable.reply (s i).old (r i).answer) := by
  obtain ⟨r,z,q⟩ := h
  refine ⟨fun i => (s i).packed (r i) (q i),?_⟩
  apply z.letWord
  exact GI.RAM.QuarticProjection.Cyclic.shorten
    (fun i => (s i).old) (fun i => (s i).faithful)
    (fun _ => groupMember) (fun _ => groupMember_spec) r
    (k.m.pull id some (fun _ _ => rfl))
    (Word.input (Γ.adjoin fun i => Solvable.reply (s i).old (r i)) none)

theorem Shown.loop (k : Shown Γ s) {N : α → ℕ} (hn : Num Γ N)
    (A : ∀ i, ℕ → Set (s i).G)
    (init : ∀ i, A i 0 = Set.univ)
    (next : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ j : ∀ i, Fin (N (e i)), Num Δ (fun i => (j i).val) →
        Answer Δ (w := w ∘ e) (fun i => s (e i)) (fun i => A (e i) (j i).val) →
        Answer Δ (w := w ∘ e) (fun i => s (e i)) (fun i => A (e i) ((j i).val+1))) :
    Answer Γ s (fun i => A i (N i)) := by
  let put := fun i j (r : Stack.Reply (A i j)) => Solvable.reply (s i).old r.answer
  have start : Word Γ (fun i => put i 0 ((s i).initial (init i))) :=
    (Word.bit _ true).append (Word.append k.src (neutralImage (fun i => (s i).old) k.m))
  have go : BoundedPass.CanStep Γ N put := by
    intro β Δ e inc j q hj hq
    exact (next inc j hj ⟨fun i => (q i).answer,hq,fun i => (q i).sound⟩).short (k.pull inc)
  obtain ⟨r,t⟩ := BoundedPass.finish put (fun i => (s i).initial (init i)) hn start
    (capacity_num k.m (k.m.mul k.m)) (fun i j r =>
      BoundedPass.space (s i).old (s i).faithful r) go
  exact ⟨_,t,fun i => (r i).sound⟩
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
