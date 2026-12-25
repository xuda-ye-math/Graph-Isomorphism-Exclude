module

public import Isomorphism.LogSquared.FrameRAM.TrailLedger

@[expose] public section

/-! # Lifting through all restrictions by a single preimage calculation -/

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
open GI.LogSquared.Positions GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH

namespace Trail
open GI.RAM.ShortRead
variable {r a : Node} (j : Trail r a) (L : Ledger r)
abbrev projection := j.take.comp r.v.q.incl
abbrev action := L.model.perm.comp j.pad
abbrev inject := L.model.faithful.comp j.injective
abbrev sectionOf := Lifts.compute r.act (j.action L) r.faithful (j.inject L) j.projection r.seeds
abbrev chosen (g : a.H) := (j.sectionOf L).pick (a.v.q.incl g)

theorem projected (g : a.H) :
    j.take (r.v.q.incl (j.chosen L g)) = a.v.q.incl g := by
  apply (j.sectionOf L).maps
  obtain ⟨h,e⟩ := j.covered g
  exact ⟨h,by rw [seed_top]; exact Subgroup.mem_top _,e⟩

theorem sameCode {m n : ℕ} {x : Perm m} {y : Perm n} (e : m = n) (h : HEq x y) :
    (Codec.permutation m).put x = (Codec.permutation n).put y := by
  cases e
  rw [eq_of_heq h]

variable {r a : α → Node} {L : ∀ i, Ledger (r i)} {j : ∀ i, Trail (r i) (a i)}
namespace Indexed
variable (u : Indexed Γ L j)
include u

set_option maxHeartbeats 640000 in
theorem tables :
    PermList Γ (fun i => (r i).seeds.map (((j i).action (L i)).comp (j i).projection)) := by
  let s := fun i => (r i).seeds
  let f := fun i => ⇑(r i).act
  have n := Atom.Probe.count (l := s) (f := f) u.entry.seeds
  have he := Atom.Probe.entries (l := s) (f := f) u.entry.seeds u.entry.degree
  let k := fun i => (s i).length
  have inc : Inclusion Γ (Γ.bindFin k) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have hg := u.cuts inc (fun z => (j z.1).omitSet) (u.pull inc).mask
    (fun z => (r z.1).v.q.incl ((s z.1).get z.2))
    (Word.congr he fun z => by simp only [Model.agrees,f])
  apply Atom.Probe.mapTables (n := fun i => (r i).degree) (l := s)
    (fun i => ⇑(((j i).action (L i)).comp (j i).projection)) n
  apply Word.congr hg
  intro z
  simp only [Model.cropped,action,projection,MonoidHom.comp_apply,round,omitSet]

theorem lift {p : ∀ i, (a i).Model} (ok : ∀ i, (j i).Aligned (L i).model (p i))
    (g : ∀ i, (a i).H) (h : Scan.Table Γ (fun i => (a i).act (g i))) :
    Scan.Table Γ (fun i => (r i).act ((j i).chosen (L i) (g i))) := by
  apply Pullback.preimage (fun i => (r i).act) (fun i => (j i).action (L i))
    (fun i => (r i).faithful) (fun i => (j i).inject (L i)) (fun i => (j i).projection)
    (fun i => (r i).seeds) u.entry.degree u.entry.degree u.entry.seeds u.tables
    (fun i => (a i).v.q.incl (g i))
  apply Word.congr h
  intro i
  exact sameCode (j i).degree (HEq.trans (heq_of_eq ((p i).agrees (g i)).symm)
    (ok i ((a i).v.q.incl (g i))))
end Indexed
end Trail

end Node

end GI.LogSquared.FrameRAM
end
