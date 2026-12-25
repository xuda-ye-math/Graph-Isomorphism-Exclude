module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Open
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Packed
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Descend

@[expose] public section

/-!
# Reading and restoring the single-parent direct section

The distinguished parent is fixed by every element, and the direct
job uses the identity alignment. Its restriction therefore preserves
the visible cosets even on empty cells. The final answer first
descends through the joint projection and only then is shortened.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.Tables GI.Tables.Fixed
open GI.Quartic.OrdinaryRAM.Regular.Layers

theorem shift_one {H : Type} [Group H] (a : Answer H) : Fixed.shift 1 a = a := by
  cases a <;> simp [Fixed.shift]

section Scope

variable {G H : Type} [Group G] [Group H] {d s : ℕ} {R : Numbered d s G}
    (S : Scope R H)

theorem send_reply (z : Answer H) :
    Pullback.reply R.action (S.send z) = Pullback.reply S.base.action z := by
  cases z with
  | none => rfl
  | some a =>
    simp only [Pullback.reply,Scope.send,Option.map_some,Meet.project_twice]
    rfl

theorem read_reply (a : Answer G) (onto : ∀ g, S.embed (S.back g) = g) :
    Pullback.reply S.base.action (S.read a) = Pullback.reply R.action a := by
  rw [← send_reply]
  have eq : S.send (S.read a) = a := by
    cases a with
    | none => rfl
    | some z =>
      simp only [Scope.send,Scope.read,Option.map_some,GeneratorCoset.project,
        GeneratorCoset.lift,List.append_nil,List.map_map,Function.comp_def,onto]
      change some (⟨z.generators.map id,z.rep⟩ : GeneratorCoset G) = some z
      rw [List.map_id]
  rw [eq]

end Scope

namespace Scene

variable {r : Rates} {a : ℕ} (x : Scene r a) (h : ¬ IsMulCommutative x.factor.U)

abbrev link : Preimage.Link :=
  ⟨x.d,x.s,(x.chosen h).n,x.G,(x.joint h).acting,(x.joint h).pairs,x.R,
    x.parent h,(x.joint h).extension,(x.chosen h).points⟩

theorem back (g : x.carrier) :
    let S := (x.alignment h).scope x.y.scope
    S.embed (S.back g) = g := by
  let u := x.alignment h
  have fix : u.target.act u.a g = u.a := First.Direct.singleton x.y x.factor h _
  change ((if he : u.target.act u.a g = u.a then
      (⟨g,he⟩ : u.acting) else 1) : u.acting).val = g
  rw [dite_eq_left fix]

theorem row (j : Fin (x.alignment h).degree) :
    ((x.alignment h).row j).val = j.val :=
  (congrArg Fin.val (First.Direct.rows_eq (x.alignment h).p (x.alignment h).a
    (First.Direct.singleton x.y x.factor h) j)).symm

theorem cell (i j : Fin (x.alignment h).degree) :
    Pullback.reply (x.parent h).base.action (x.cells h i j) =
      Pullback.reply x.base.action (x.grid ((x.alignment h).row i) ((x.alignment h).row j)) := by
  let u := x.alignment h
  refine (read_reply (u.scope x.y.scope) (u.adjusted i j) (x.back h)).trans ?_
  change Pullback.reply x.base.action (Fixed.shift (1 : x.carrier)⁻¹
    (x.grid (u.row i) (x.act.act (u.row j) 1))) = _
  erw [inv_one,shift_one,RightAction.act_one]

theorem restored_reply (b : Answer (x.joint h).acting) :
    Pullback.reply x.base.action ((x.alignment h).restore x.y.scope b) =
    Pullback.reply (x.parent h).base.action b := by
  change Pullback.reply x.base.action (Fixed.shift 1
    (((x.alignment h).scope x.y.scope).send b)) = _
  rw [shift_one]
  exact send_reply _ _

end Scene

variable {α : Type} {Γ : Context α} {r : Rates} {a : ℕ} {z : α → Scene r a}

theorem Visible.link (v : Visible Γ z) (h : ∀ i, ¬ IsMulCommutative (z i).factor.U) :
    Preimage.Known Γ (fun i => (z i).link (h i)) :=
  ⟨v.size,(v.parsed h).points,(v.parsed h).cols⟩

end GI.Quartic.TableRAM.Primitive

