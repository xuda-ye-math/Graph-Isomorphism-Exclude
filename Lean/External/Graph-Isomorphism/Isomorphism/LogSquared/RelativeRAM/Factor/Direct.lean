module

public import Isomorphism.LogSquared.RelativeRAM.Factor.Input

@[expose] public section

/-! # The first noncommutative normal piece in the primitive image -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeFactorPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.RelativeCascade (allowance capacity)

variable {p : α → Problem} {main : GI.CFSG} {r : Rates}
    {y : ∀ i, Request (p i)}

abbrev direct (u : Problem) (ha : ¬u.abelian) : Request u :=
  ⟨job u.x.D u.ρ u.hp ha u.M,VisibleTable.at_bottom u.x.D u.ρ u.hf,u.legal⟩

theorem first_gens (k : Known Γ p) :
    PermList Γ (fun i => (p i).first.gens.map (p i).ρ.toPerm.range.subtype) := by
  apply Word.congr (Atom.Extract.Task.partial_list Atom.pieces (fun i => (p i).search)
    k.rows k.search)
  intro i
  change (Codec.permutation (p i).n).list.put ((p i).first.gens.map (p i).view.act) = _
  rw [show (p i).view.act = (p i).ρ.toPerm.range.subtype from MonoidHom.ext (p i).action]
  rfl

theorem at_self {H : Type} [Group H] {s d n : ℕ} (R : Numbered d s H)
    (σ : RightAction H (Fin n)) (a : Fin n) : RelativeCascade.Selected R σ a 1 := by
  obtain ⟨l,hl⟩ := Sift.stages_head σ a R.gens (Fintype.card (Fin n))
  refine ⟨⟨Sift.stabilizerList σ a R.gens,1⟩,?_,rfl⟩
  simp only [transporter,Sift.orbitReps,hl,List.find?_cons,RightAction.act_one,
    decide_true,Option.map_some]

theorem direct_data (k : Known Γ p) (ha : ∀ i, ¬(p i).abelian) :
    Data Γ p (fun i => direct (p i) (ha i)) := by
  let D := fun i => cover (p i).x.D (p i).ρ
  have cols : Scan.Batch Γ (fun i => (D i).base.gens.map (First.Factor.visible (D i))) := k.cols
  have hs := k.coords.size
  refine ⟨k,?_,?_,?_,Num.const _ 0,?_,fun i => at_self _ _ _,?_⟩
  · exact packet_columns (fun i => (p i).x.D.base) (fun i => (p i).ρ)
      (fun i => (p i).M) hs k.rows k.cols k.grid
  · exact First.Joint.Lift.first_word D (fun _ => []) hs k.rows cols
      (PermList.empty (fun i => (p i).n))
  · exact First.Joint.Lift.first_word D (fun i => (p i).first.gens)
      hs k.rows cols (first_gens k)
  · apply Word.congr (Scan.Table.identity hs)
    intro i
    exact congrArg (Codec.permutation (p i).x.s).put (map_one (p i).x.D.base.action).symm
  · intro i
    exact ((p i).hn.trans (capacity _)).trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)

theorem simple (run : Runs main r) : SimpleRuns main r := by
  intro α Γ p k ha
  exact run (direct_data k ha) (fun i => narrow (p i).x.D (p i).ρ (p i).hp (ha i) (p i).hn)

end GI.LogSquared.Wide.Wire.RelativeFactorPlay
end
