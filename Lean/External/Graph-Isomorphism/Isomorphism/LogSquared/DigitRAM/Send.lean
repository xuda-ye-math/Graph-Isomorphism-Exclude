module

public import Isomorphism.LogSquared.DigitRAM.Activity
public import Isomorphism.LogSquared.ProjectionRAM.Test

@[expose] public section

/-! # An exact binary filter on the aligned paired coset -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.DigitRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Tables.Fixed GI.LogSquared.Cyclic GI.FiniteAlgebra.Transport
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α}
set_option maxRecDepth 3500
set_option maxHeartbeats 650000

namespace Station
variable (s : Station)
open GI.RAM.ShortRead
open GI.Faithful.Window
open GI.LogSquared.ProjectionRAM
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear
open GI.RAM.First.Quartic.LabelScheme

def task (a : GeneratorCoset s.W) := Filter.task a s.act (colour s.t s.m s.p s.E)

def request (a : GeneratorCoset s.W) : WindowCall.Request :=
  ⟨s.d,s.task a,count_le s.m s.p s.t s.prime,Filter.small _ _ _⟩

abbrev mark (w : Fin s.dim) := (finProdFinEquiv.symm w : Fin s.t.q × Fin s.width).2.val = 0

theorem colours : List.ofFn (colour s.t s.m s.p s.E) =
    List.ofFn (fun i => decide (s.mark i)) := by
  apply congrArg List.ofFn
  funext i
  rw [Bool.eq_iff_iff,decide_eq_true_iff]
  exact s.marked i

theorem compressed (a : GeneratorCoset s.W) :
    compressGenerators (a.generators.map s.act) = (s.task a).gens := by
  have k := Window.compress_map (MonoidHom.id (Perm s.dim)) Function.injective_id
    (GI.Faithful.Relative.correct (MonoidHom.id (Perm s.dim)) Function.injective_id) groupMember_spec (a.generators.map s.act)
  simp only [MonoidHom.coe_id,List.map_id] at k
  exact k

namespace Read
variable {q : α → Station} (h : Read Γ q)
    (a : ∀ i, GeneratorCoset (q i).W)
    (ha : Word Γ (fun i => Pullback.coset (q i).source (a i)))
include h


theorem marks :
    Word Γ (fun i => List.ofFn (colour (q i).t (q i).m (q i).p (q i).E)) := by
  let n := fun i => (q i).dim
  have b := GI.RAM.Quartic.Focus.second (k := fun z : Σ i, Fin (n i) => (q z.1).t.q)
    (w := Sigma.snd) (h.size.liftFin n) (Num.finIndex Γ n)
  have a := Direct.Mask.bits (p := fun i w => (q i).mark w) h.dim
    (bit_eq_num b (Num.const _ 0))
  exact a.congr fun i => (colours (q i)).symm

include ha in
theorem mapped :
    PermList Γ (fun i => (a i).generators.map (q i).act) ∧
    Scan.Table Γ (fun i => (q i).act (a i).rep) := by
  have t := h.blocks.add (h.blocks.mul h.degree)
  let L := fun i => (a i).generators
  let n := fun i => (L i).length
  let f := fun i => ⇑(q i).source
  obtain ⟨p,r⟩ := Pullback.parts (fun i => (q i).source) a (t.add t) ha
  have u := Atom.Probe.entries (l := L) (f := f) p (t.add t)
  have g := (h.liftFin n).action (fun z => (L z.1).get z.2) u
  exact ⟨Atom.Probe.mapTables (l := L) _ (Atom.Probe.count (l := L) (f := f) p) g,
    h.action (fun i => (a i).rep) r⟩

include ha in
theorem send : Word Γ (fun i => ((q i).task (a i)).encode) := by
  obtain ⟨l,r⟩ := h.mapped a ha
  have u : PermList Γ (fun i => ((q i).task (a i)).gens) :=
    Word.congr (l.compressed h.dim) (fun i => congrArg (Codec.permutation _).list.put
      (compressed (q i) (a i)))
  exact (h.dim.put.append (Word.append u (r.inv h.dim))).append h.marks

end Read

end Station

end GI.LogSquared.DigitRAM
end
