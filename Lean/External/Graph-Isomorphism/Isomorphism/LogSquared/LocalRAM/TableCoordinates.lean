module

public import Isomorphism.LogSquared.LocalRAM.TableOccupied

@[expose] public section

/-! # Reading both actions on every element of a restricted scope -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TablesRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

variable {α : Type} {Γ : Formula.Context α} {x : α → Fiber}
open GI.RAM.ShortRead
variable (a b : ∀ i, (x i).Coset)

structure Coordinates (Γ : Formula.Context α) (x : α → Fiber) : Prop where
  size : Num Γ (fun i => (x i).s)
  gens : PermList Γ (fun i => (x i).R.gens.map (x i).R.action)
  split : TableLocal.Given Γ (fun i => (x i).R) (fun i => (x i).S)

namespace Fiber

variable (z : Fiber)
abbrev data := (SplitFrame.base z.S z.X.w).pull (z.D.embed.comp (MonoidHom.id z.H))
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
  ⟨h.size.weaken inc,h.gens.weaken inc,h.split.pull e inc.port inc.value⟩

theorem shape : Shape Γ (fun i => (x i).raw (a i) (b i)) :=
  ⟨Num.const Γ 1,h.split.topSize,h.split.localSize⟩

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
  have t := h.transfer (fun i => (x i).S.top) h.split.topSize h.split.top g hg
  have l := h.transfer (fun i => (x i).S.localAction) h.split.localSize h.split.small g hg
  exact (h.shape a b).pair (z := fun i => (x i).lift (g i))
    ⟨Scan.Table.identity (Num.const Γ 1),t.liftFin (fun _ => 1)⟩
    ⟨Scan.Table.identity (Num.const Γ 1),l.liftFin (fun _ => 1)⟩

end Coordinates

end GI.LogSquared.Wide.Wire.TablesRun
end
