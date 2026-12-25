module

public import Isomorphism.LogSquared.LocalRAM.SweepDiagonal

@[expose] public section

/-! # Instantiating the walk at an actual ordinary address -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Sweep

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open Bilateral
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.RAM.Quartic.Aligned.Common

structure Station (y : Wire.Job) (e : ℕ) where
  c : Rules
  w : ℕ
  u : ℕ
  N : ℕ
  work : ℕ
  calls : ℕ
  space : Early.Space y.F c w u N e
  tables : Focused.TablesAt y.F c w u N work calls
  fee : ℕ
  f : Inputs y.F c w u
  script : Limited y.F c w u → Script

namespace Station

variable {e : ℕ} {y : Wire.Job} (a : Station y e)

def port : Port := ⟨y.d,y.j,y.F,a.c,a.w,a.u,a.N,a.work,a.calls,a.tables,a.f,a.script⟩

variable (main : GI.CFSG) (z : y.OrdinaryAt e) (p : (Wire.Job.asInput z).Pair)

abbrev row := Wire.Job.directRow z p

abbrev first := (Early.first main z a.space a.tables a.fee p).body

def room : Room a.port (Early.letters y.F) ((row z p).lo.source p).Q :=
  ⟨Early.degree y.j e,a.fee,Early.capacity main z a.space _,a.space.packets⟩

abbrev direct :=
  let r := row z p
  let _ := (r.left.pair_injective r.right).decidableEq
  Focused.Diagonal.run a.tables (a.room main z p).space a.space.packets
    (Wide.Rows.diagonal r.lo p) (Early.length main z p)
    r.shortNumber.classBound (Early.rows main z p) (r.left.passes r.right) 1
    (Wide.Rows.shift r.lo p)⁻¹ a.fee

theorem first_eq : a.first main z p = a.direct main z p := by
  unfold first Early.first direct
  rfl

theorem code (b : Option (row z p).shortState) :
    (row z p).shortCode b = Solvable.reply (Wide.Rows.diagonal (row z p).lo p).cover b := rfl

variable {α : Type} {Γ : Formula.Context α}
    {Y : α → Wire.Job} (A : ∀ i, Station (Y i) e)
    (Z : ∀ i, (Y i).OrdinaryAt e) (P : ∀ i, (Wire.Job.asInput (Z i)).Pair)

theorem start (v : Visible Γ (fun i => row (Z i) (P i)))
    (scale : Num Γ (fun i => (Scales.mk (Y i).d).P))
    (tables : TablesPlay Γ (fun i => (A i).port))
    (ok : ∀ i q, Wide.valid q ((A i).f q)) :
    Plays Γ (fun i => (A i).port.log ((A i).first main (Z i) (P i)))
      (fun i => (row (Z i) (P i)).shortCode ((A i).port.output ((A i).first main (Z i) (P i)))) := by
  let r := fun i => row (Z i) (P i)
  let _inst := fun i => ((r i).left.pair_injective (r i).right).decidableEq
  have played := diagonal (x := fun i => (A i).port) (fun i => (A i).room main (Z i) (P i))
    (fun i => Wide.Rows.diagonal (r i).lo (P i))
    (fun i => Early.length main (Z i) (P i))
    (fun i => (r i).shortNumber.classBound) (fun i => Early.rows main (Z i) (P i))
    (fun i => (r i).left.passes (r i).right)
    (fun _ => 1) (fun i => (Wide.Rows.shift (r i).lo (P i))⁻¹)
    (v.twin main scale) (v.unchanged main scale) (v.shortOffset main scale) tables ok
  apply played.congr
  · intro i
    rw [first_eq]
    rfl
  intro i
  rw [first_eq,code]
  rfl

end Station

end GI.LogSquared.Wide.Wire.Sweep
end
