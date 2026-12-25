module

public import Isomorphism.LogSquared.QuotientRAM.Values

@[expose] public section

/-! # One- and two-factor projections in polynomial bit time -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.QuotientChief
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m : ℕ} (c : Cover (Fin m))

namespace Piece

variable {c} (P : Piece c)

def pairInput (i j : P.Index) (s : List P.group) :=
  Codec.nat.put i.val ++ (Codec.nat.put j.val ++ (P.label s ++ P.request))

structure Query where
  degree : ℕ
  cover : Cover (Fin degree)
  layer : Piece cover
  first : layer.Index
  second : layer.Index
  source : List layer.group

def Query.packet (x : Query) := x.layer.pairInput x.first x.second x.source

def Query.reply (x : Query) :=
  x.layer.label (x.layer.outputList x.first x.second x.source)

theorem pair_cost : CoreRAM.Polynomial Query.packet Query.reply := by
  apply CoreRAM.polynomial
  intro α Γ e h
  unfold Query.packet pairInput label at h
  obtain ⟨i,y⟩ := readNat h
  obtain ⟨j,v⟩ := readNat y
  obtain ⟨s,w⟩ := Explicit.Wire.readList v
  let p := fun a => (e a).layer
  exact pair_list p (given p w) (fun a => (e a).first) (fun a => (e a).second) i j
    (fun a => (e a).source) s

/-- Project all generators simultaneously and return a generating list
of the full inverse image, even if the input list omitted the kernel. -/
theorem projections :
    ∃ (p : RAM.Program) (b : ℕ), ∀ (m : ℕ) (c : Cover (Fin m)) (P : Piece c)
      (i j : P.Index) (s : List P.group),
      (∀ k g, P.coordinates (P.keep i j g) k =
        if k = i ∨ k = j then P.coordinates g k else 1) ∧
      ∃ t : List P.group, listGroup t = ((P.image s).map (P.keep i j)).comap P.projection ∧
        RunsIn p (P.pairInput i j s) (P.label t) (((P.pairInput i j s).length+2)^b) := by
  obtain ⟨p,b,run⟩ := pair_cost
  exact ⟨p,b,fun m c P i j s => ⟨P.keeps i j,_,P.output_exact i j s,run ⟨m,c,P,i,j,s⟩⟩⟩

end Piece

end GI.LogSquared.QuotientChief
end
