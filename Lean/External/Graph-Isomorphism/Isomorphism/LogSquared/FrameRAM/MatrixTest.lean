module

public import Isomorphism.LogSquared.FrameRAM.MatrixImage
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Radical.Compute

@[expose] public section

/-! # One row containing all displayed vectors tests the common action kernel -/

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
open GI.LogSquared.Positions GI.RAM.ShortRead
namespace MatrixImage
abbrev view (v : Node) := Pullback.numbered v.act v.faithful

variable {v : Node} {s : List v.v.P.I} (D : v.Book s)

def allVectors : v.axes.Frame := (D.vec.rows,[])

theorem all_iff (g : v.H) :
    g ∈ v.axes.row (allVectors D) ↔ quotient v g = 1 := by
  rw [Named.row_eq,Subgroup.mem_inf,GI.LogSquared.Positions.Tests.mem,
    GI.LogSquared.Positions.Tests.mem]
  simp only [allVectors,CoverTable.all,List.not_mem_nil,IsEmpty.forall_iff,forall_const]
  constructor
  · intro h
    apply Subtype.ext
    funext i
    exact ((v.axes.action i).vectors.ker_iff_fixed g).mpr (fun x => h.1 ⟨i,x⟩)
  intro h
  refine ⟨?_,fun _ => trivial⟩
  intro x
  exact ((v.axes.action x.1).vectors.ker_iff_fixed g).mp
    (MonoidHom.mem_ker.mpr (congrFun (congrArg Subtype.val h) x.1)) x.2

variable {a : α → Node} {l : ∀ i, List (a i).v.P.I} {b : ∀ i, (a i).Book (l i)}

theorem stamp (h : Book.Read Γ b) :
    Word Γ (fun i => (b i).stamp (allVectors (b i))) := by
  have t := Solvable.Multiplicative.map_nats (fun i => (b i).vec.rows)
    (fun i => Roster.rank (b i).vec) h.primal
    ((Num.finIndex Γ _).congr fun z => (Roster.rank_at _ z.2).symm)
  exact t.append (Word.const Γ (Codec.nat.list.put []))

theorem visible (h : Book.Read Γ b) :
    GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical.KernelTest Γ
      (fun i => view (a i)) (fun i => quotient (a i)) := by
  intro β Δ e r hr g hg
  have c : Inclusion Γ Δ e := ⟨r,hr⟩
  have x : Scan.Table Δ (fun i => (a (e i)).act (g i)) := Word.congr hg fun i =>
    congrArg (fun w : (a (e i)).H →* Perm (a (e i)).degree =>
      (Codec.permutation _).put (w (g i))) (Pullback.numbered_act _ _)
  apply (h.fixed c (fun i => allVectors (b (e i))) g ((stamp h).weaken c) x).congr
  exact fun i => congrArg bit (propext (all_iff _ _))

end MatrixImage

end Node

end GI.LogSquared.FrameRAM
end
