module

public import Isomorphism.LogSquared.RelativeRAM.Table.Occupied
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Terminal.Rebase.HintRows

@[expose] public section

/-! # Reading the quotient presentation and the inherited kernel at every scope -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

variable {α : Type} {Γ : Formula.Context α} {x : α → Fiber}
open GI.RAM.ShortRead
variable (a b : ∀ i, (x i).Coset)

open GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame.Rebase (hintList)

structure Head (Γ : Formula.Context α) (v : α → Atlas) : Prop where
  size : Num Γ (fun i => (v i).s)
  gens : PermList Γ (fun i => (v i).R.gens.map (v i).R.action)
  rels : PermList Γ (fun i => (v i).T.relations.map (v i).R.action)
  lifts : PermList Γ (fun i => (v i).T.lifts.map (v i).R.action)

theorem Head.pull {v : α → Atlas} (p : Head Γ v) {β : Type} {Δ : Formula.Context β}
    {e : β → α} (inc : Inclusion Γ Δ e) : Head Δ (fun i => v (e i)) :=
  ⟨p.size.weaken inc,p.gens.weaken inc,p.rels.weaken inc,p.lifts.weaken inc⟩

structure Coordinates (Γ : Formula.Context α) (x : α → Fiber) : Prop where
  head : Head Γ (fun i => (x i).toAtlas)

namespace Fiber

variable (z : Fiber)
abbrev data := (TerminalEntry.base z.T (noExtra z.X.d) (MonoidHom.id z.G) 1 (TerminalEntry.plain z.μ) z.X.w).pull (z.D.embed.comp (MonoidHom.id z.H))
abbrev raw (a b : z.Coset) :=
  z.data.ticket (Wide.Room.copy a) (Wide.Room.copy b) le_rfl z.room.one.limit
abbrev lift := (Wreath.map (Fin 1) z.data.embed).comp (Tables.Pair.embed z.H)
abbrev joint (a b : z.Coset) := (z.raw a b).onSource.comp z.lift

end Fiber

namespace Coordinates
variable (h : Coordinates Γ x)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Coordinates Δ (fun i => x (e i)) :=
  ⟨h.head.pull inc⟩

theorem size : Num Γ (fun i => (x i).s) := h.head.size

theorem gens : PermList Γ (fun i => (x i).R.gens.map (x i).R.action) := h.head.gens

theorem relations : PermList Γ (fun i => (x i).relations.map (x i).D.base.action) := by
  apply Word.congr (h.head.rels.compressed h.size)
  intro i
  apply congrArg (Codec.permutation _).list.put
  dsimp only [Fiber.relations,VisibleTable.relations]
  rw [Fibers.compress_map]
  apply congrArg
  rw [List.map_map]
  apply List.map_congr_left
  intro g hg
  have hk : g ∈ (x i).μ.ker := by
    rw [← (x i).T.invisible]
    exact Subgroup.subset_closure hg
  obtain ⟨y,rfl⟩ := (x i).hi hk
  dsimp only [Function.comp_apply]
  rw [(x i).D.inverse]
  rfl

theorem shape : Shape Γ (fun i => (x i).raw (a i) (b i)) :=
  ⟨Num.const Γ 1,h.size,Num.const Γ 0⟩

theorem transfer {m : α → ℕ} (f : ∀ i, (x i).G →* Perm (m i)) (hm : Num Γ m)
    (hf : PermList Γ (fun i => (x i).R.gens.map (f i))) (g : ∀ i, (x i).H)
    (hg : Scan.Table Γ (fun i => (x i).D.base.action (g i))) :
    Scan.Table Γ (fun i => f i ((x i).D.embed (g i))) := by
  have p := Atom.Lift.transfer (fun i => (x i).R.action) f (fun i => (x i).R.injective)
    (fun i => (x i).R.gens) (fun i => [(x i).D.embed (g i)]) (fun i => (x i).R.generated)
    h.size hm h.gens hf ((Num.const Γ 1).put.append (Word.append hg (Word.const Γ [])))
  exact p.get hm (i := fun _ => ⟨0,Nat.lt_succ_self 0⟩) (Num.const Γ 0)

theorem joint_table (g : ∀ i, (x i).H)
    (hg : Scan.Table Γ (fun i => (x i).D.base.action (g i))) :
    Scan.Table Γ (fun i => (x i).joint (a i) (b i) (g i)) := by
  have t := hg
  have l := Scan.Table.identity (Num.const Γ 0)
  exact (h.shape a b).pair (z := fun i => (x i).lift (g i))
    ⟨Scan.Table.identity (Num.const Γ 1),t.liftFin (fun _ => 1)⟩
    ⟨Scan.Table.identity (Num.const Γ 1),l.liftFin (fun _ => 1)⟩

end Coordinates

end GI.LogSquared.Wide.Wire.RelativeRun
end
