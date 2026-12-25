module

public import Isomorphism.LogSquared.FrameRAM.SummandImageRows

@[expose] public section

/-! # Saturate an image within a charged cap while retaining original representatives -/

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
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead
namespace Fibre
namespace Task
variable (w : Task)

def entry (k : Fin w.display.n) : w.H :=
  w.lifts.get (k.cast (List.length_map w.map))

theorem atEntry (k : Fin w.display.n) :
    w.map (w.entry k) = w.display.rows.get k := by
  have e {A B : Type} (f : A → B) (l : List A) (t : Fin (l.map f).length) :
      f (l.get (t.cast (List.length_map f))) = (l.map f).get t := by
    simp only [List.get_eq_getElem,List.getElem_map,Fin.val_cast]
  exact e _ _ k

theorem rank_entry (k : Fin w.display.n) : w.display.rank (w.map (w.entry k)) = k := by
  rw [atEntry]
  exact w.display.rank.apply_symm_apply k

def lift (x : w.target) := w.entry (w.display.rank x)

theorem section_eq (x : w.target) : w.map (w.lift x) = x :=
  w.display.rank.injective (w.rank_entry _)

end Task

open GI.RAM.First.Affine.Chart

structure Read (Γ : Formula.Context α) (w : α → Task) : Prop where
  degree : Num Γ (fun i => (w i).n)
  lifts : PermList Γ (fun i => (w i).lifts.map (w i).u)
  eq : Seed.Matches Γ (fun i => (w i).move) (fun _ => 1) (fun i => (w i).u)

theorem read (w : α → Task) (d : ∀ i, List (w i).G)
    (e : ∀ i, listGroup (d i) = (w i).π.ker)
    (hn : Num Γ (fun i => (w i).n))
    (hl : PermList Γ (fun i => (w i).l.map (w i).f))
    (hd : PermList Γ (fun i => (d i).map (w i).f))
    {c : α → ℕ} (hc : Num Γ c) (hb : ∀ i, Nat.card (w i).target ≤ c i) :
    Read Γ w := by
  have hm : Seed.Matches Γ (fun i => (w i).move) (fun _ => 1) (fun i => (w i).u) := by
    intro β Δ a port hp x y hx hy
    have sz := hn.pull a port hp
    have test := PermList.member (Word.pull hd a port hp) (hx.mul (hy.inv sz) sz) sz
    exact test.congr fun z =>
      congrArg bit (propext ((w (a z)).equal _ (e (a z)) (x z) (y z)))
  refine ⟨hn,?_,hm⟩
  have hs : PermList Γ (fun i => (w i).roots.map (w i).u) :=
    Word.congr hl fun i => congrArg (Codec.permutation _).list.put (w i).seedRows.symm
  have ht := Seed.stages (fun i => (w i).move) (fun _ => 1)
    (fun i => (w i).u) (fun i => (w i).roots) hn hc hs
    (fun i => by rw [Task.saturated _ (hb i),Task.card]; exact hb i) hm
  apply Word.congr ht
  intro i
  dsimp only
  rw [Task.saturated _ (hb i)]
end Fibre

end Summand

end Node

end GI.LogSquared.FrameRAM
end
