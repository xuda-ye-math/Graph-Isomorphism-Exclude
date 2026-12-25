module

public import Isomorphism.LogSquared.FrameRAM.ImageResidual

@[expose] public section

/-! # Project the original correction generators to the residual kernel without enumeration -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.LogSquared.Positions GI.Faithful GI.RAM.ShortRead
open scoped _root_.Classical

namespace Sheet

open GI.Service
abbrev cutPerm {v : Sheet} (p : v.node.Model) (g : v.node.H) :=
  p.cropped v.B (v.node.v.q.incl g)

theorem residual_tables {v : Sheet} (p : v.node.Model) (x : v.Mark) :
    (residualGens x).map (numbering p x).act = v.s.map (cutPerm (v := v) p) := by
  let u := cutPerm (v := v) p
  have h (g : v.K) : (numbering p x).act (send x (fixedLabel x g)) = u g.val := by
    dsimp only [u,cutPerm,Model.cropped]
    rw [Model.clip_eq]
    rfl
  rw [residualGens,Batch.residualList,Batch.pullList,List.map_map,List.map_map]
  have eq : ((⇑(numbering p x).act ∘ ⇑(send x)) ∘ fixedLabel x) = u ∘ v.K.subtype :=
    funext h
  rw [eq]
  exact (List.map_map (l := fullList v.K v.s v.correct) (f := ⇑v.K.subtype)
    (g := u)).symm.trans (congrArg (List.map u) (liftList_map _ _ v.correct.le))

variable {b : α → Sheet} {l : ∀ i, List (b i).node.v.P.I} {p : ∀ i, (b i).node.Model}

theorem Read.residual (h : Read Γ b) (c : Model.Cuts Γ p l)
    (m : Mask Γ (fun i => (b i).node) l (fun i => (b i).B)) (x : ∀ i, (b i).Mark) :
    PermList Γ (fun i => (residualGens (x i)).map (numbering (p i) (x i)).act) := by
  let s := fun i => (b i).s
  let f := fun i => ⇑(b i).node.act
  have n := Atom.Probe.count (l := s) (f := f) h.gens
  have he := Atom.Probe.entries (l := s) (f := f) h.gens h.data.degree
  let k := fun i => (s i).length
  have inc : Inclusion Γ (Γ.bindFin k) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have hm : Mask (Γ.bindFin k) (fun z => (b z.1).node) (fun z => l z.1)
      (fun z => (b z.1).B) := by
    intro β Δ e j
    exact m (e := Sigma.fst ∘ e) ⟨j.port ∘ some,fun r i => j.value (some r) i⟩
  have hg := c inc (fun z => (b z.1).B) hm
    (fun z => (b z.1).node.v.q.incl ((s z.1).get z.2))
    (Word.congr he fun z => by simp only [Model.agrees,f])
  apply Word.congr (Atom.Probe.mapTables (n := fun i => (b i).node.degree)
    (l := s) (fun i => cutPerm (v := b i) (p i)) n hg)
  intro i
  exact congrArg (Codec.permutation _).list.put (residual_tables (p i) (x i)).symm

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
