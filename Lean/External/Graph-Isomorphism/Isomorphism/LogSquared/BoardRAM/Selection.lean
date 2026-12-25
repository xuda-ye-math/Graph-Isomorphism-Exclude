module

public import Isomorphism.LogSquared.BoardRAM.Filter

@[expose] public section

/-! # Retained points keep the relative order of the full list -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ShortBoards
open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
set_option maxRecDepth 2600
set_option maxHeartbeats 650000

namespace Filter

structure Sample where
  X : Type
  [dec : DecidableEq X]
  l : List X
  nd : l.Nodup
  all : ∀ x, x ∈ l
  test : X → Prop
  [choose : DecidablePred test]
  f : X → ℕ
  inj : Function.Injective f

attribute [instance] Sample.dec Sample.choose
namespace Sample
variable (u : Sample)
abbrev n := u.l.length
def dir : Directory where
  A := Subtype u.test
  l := kept u.l u.test
  nd := nodup _ _ u.nd
  all a := List.mem_filterMap.mpr ⟨a.val,u.all a.val,dite_eq_left a.property⟩
  row x := u.f x.val
  pos x := u.f x.val
  unique _ _ h _ := Subtype.ext (u.inj h)

theorem size : (∑ j : Fin u.n, bit (u.test (u.l.get j))) = u.dir.length := by
  rw [← Filter.length]
  exact congrArg List.length (List.dedup_eq_self.mpr u.dir.nd).symm

theorem display {s : α → Sample} (hn : Num Γ (fun i => (s i).n))
    (ht : Num (Γ.bindFin fun i => (s i).n)
      (fun z => bit ((s z.1).test ((s z.1).l.get z.2))))
    (hf : Num (Γ.bindFin fun i => (s i).n)
      (fun z => (s z.1).f ((s z.1).l.get z.2))) :
    Directory.Display Γ (fun i => (s i).dir) := by
  have length := (Num.sumFin hn (f := fun i j => bit ((s i).test ((s i).l.get j))) ht).congr
    (fun i => (s i).size)
  have col := (RowMarks.tabulate hn (fun i j => if (s i).test ((s i).l.get j) then
    Codec.nat.put ((s i).f ((s i).l.get j)) else []) (RowMarks.filtered ht hf)).congr
    (fun i => (Filter.values (s i).l (s i).test (s i).f).symm)
  exact ⟨length,col,col⟩

end Sample
end Filter

end GI.LogSquared.Wide.Wire.ShortBoards
end
