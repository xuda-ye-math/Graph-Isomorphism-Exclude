module

public import Isomorphism.LogSquared.FactorRAM.Product

@[expose] public section

/-! # Bounded reverse traversal of the stabilizer chain -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.FactorPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.TablesRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.Cascade (allowance capacity)

open GI.Sift GI.Abelian.Realize
namespace Transversals

variable (v : α → Atom.View) (s : ∀ i, List (v i).G)
    (hn : Num Γ (fun i => (v i).n))
    (hs : PermList Γ (fun i => (s i).map (v i).act))
include hn hs

theorem list_word {c : α → ℕ} (hc : Num Γ c)
    (bounded : ∀ i, (v i).D.order (s i) ≤ c i) :
    PermList Γ (fun i => (ChainElements.read
      (ChainElements.chain (v i).D (s i))).map (v i).act) := by
  let xs := fun i => (v i).D.points
  let k := fun i => (xs i).length
  let l := fun i => strongList (v i).D.ρ (xs i) (s i)
  let t := fun i => partialList (v i) (l i) (xs i)
  let w := fun i j => (Codec.permutation (v i).n).list.put ((t i j).map (v i).act)
  let Δ := (Γ.bindFin k).adjoin (fun z => w z.1 z.2.val)
  have hk : Num Γ k := hn.congr (fun i => ((v i).D.length.trans (v i).size).symm)
  have hl := Atom.Strong.strongList v s xs hn hs (Atom.Pointwise.all_points v hn)
  have start : Word Γ (fun i => w i 0) := by
    apply Word.congr ((PermList.empty (fun i => (v i).n)).cons (Scan.Table.identity hn))
    intro i
    simp only [w,t,initial,List.map_cons,List.map_nil,map_one]
  have inc : Inclusion Γ Δ Sigma.fst := ⟨fun j => some (some j),fun _ _ => rfl⟩
  have ord := (hk.liftFin k).sub ((Num.finIndex Γ k).add (Num.const _ 1))
  have r := row_list (Γ := Γ.bindFin k) (fun z => v z.1) (fun z => l z.1)
    (hn.liftFin k) (hl.liftFin k) (fun z => index (v z.1) (xs z.1) z.2) ord
  have now : PermList Δ (fun z => (t z.1 z.2.val).map (v z.1).act) := Word.input Δ none
  have next : Word Δ (fun z => w z.1 (z.2.val+1)) := by
    apply Word.congr (Transversals.product (Γ := Δ) (fun z => v z.1) (fun z => t z.1 z.2.val)
      (hn.weaken inc) now (fun z => row (v z.1) (l z.1) (xs z.1)
        (index (v z.1) (xs z.1) z.2)) (Word.pull (Δ := Δ) r id some (fun _ _ => rfl)))
    intro z
    dsimp only [w,t]
    rw [step]
  have size : ∀ i j, j ≤ k i → (w i j).length ≤ Atom.Probe.space (v i).n (c i) := by
    intro i j _
    apply Atom.Probe.list_size
    rw [List.length_map]
    exact (ChainElements.length _).le.trans
      ((order_tail (v i) (l i) (xs i) _).trans (bounded i))
  apply Word.congr (Word.iterateFin (v := w) start hk next (Atom.Probe.space_num hn hc) size)
  intro i
  dsimp only [w,t,k]
  rw [finish]
  rfl

end Transversals

end GI.LogSquared.Wide.Wire.FactorPlay
end
