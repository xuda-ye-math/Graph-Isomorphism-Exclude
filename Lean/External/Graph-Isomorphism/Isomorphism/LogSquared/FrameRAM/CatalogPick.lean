module

public import Isomorphism.LogSquared.FrameRAM.CatalogRead

@[expose] public section

/-! # A deterministic Sylow choice relative to a fixed list -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open Subgroup
namespace LocalSylow
variable {G : Type} [Group G]


namespace Catalog
open scoped _root_.Classical
variable (C : Catalog G) (J : Subgroup G) (p : ℕ)

def gens : List (C.K.subgroupOf J) :=
  let _ := Fintype.ofList (C.rows J) (C.all J)
  Selection.Scan.pgens p (C.rows J)

def choice : GI.Supplement.Chooser C.K := fun L q =>
  if h : q.Prime then
    let _ : Fact q.Prime := ⟨h⟩
    let _ := Fintype.ofList (C.rows L) (C.all L)
    Selection.Scan.pick q (C.rows L) (C.all L)
  else Classical.choice inferInstance

theorem exact_gens (hp : p.Prime) :
    listGroup (C.gens J p) = (C.choice J p).toSubgroup := by
  rw [choice,dite_eq_left hp]
  rfl

def input {n : ℕ} (u : G →* Perm n) (hf : Function.Injective u) (hp : p.Prime) :
    Input where
  H := C.K.subgroupOf J
  finite := Fintype.ofList (C.rows J) (C.all J)
  xs := C.rows J
  all := C.all J
  n := n
  u := u.comp (C.embed J)
  faithful := hf.comp (C.faithful J)
  p := p
  prime := hp

theorem order {n : ℕ} (u : G →* Perm n) (hf : Function.Injective u) (hp : p.Prime) :
    (C.input J p u hf hp).size = (C.rows J).length := by
  let _ := Fintype.ofList (C.rows J) (C.all J)
  have e : (C.rows J).toFinset = Finset.univ := by
    ext g
    simp [C.all J]
  change Fintype.card (C.K.subgroupOf J) = _
  rw [← Finset.card_univ,← e,List.toFinset_card_of_nodup (C.nodup J)]

end Catalog
end LocalSylow

end GI.LogSquared.FrameRAM
end
