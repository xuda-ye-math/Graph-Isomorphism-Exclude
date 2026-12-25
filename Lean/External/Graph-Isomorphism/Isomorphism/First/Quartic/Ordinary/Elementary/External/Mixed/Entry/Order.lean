module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Child.Address

@[expose] public section

/-!
# The child order through the three stages of an entry
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open GI.RAM.Quartic GI.FiniteAlgebra Module MulOpposite

open ShortRead

namespace Route

variable (z : Route)

abbrev service := z.b.x.a.rowService z.b.i

def calls := (((z.program.requests z.service).filterMap Sum.getLeft?).filterMap
  (z.b.x.a.lower z.b.i))

abbrev result := z.program.run z.service
abbrev output := Pullback.reply z.b.x.act z.result

theorem empty (e : z.aim = none) : z.calls = [] := by
  rw [calls,z.misses e]
  rfl

theorem rejected (e : z.aim = none) : z.output = [false] := by
  rw [output,result,z.misses e]
  rfl

end Route

private theorem onlyFirst {A B C : Type} (x : List A) (y : List B) (z : List C) :
    (x.map Sum.inl ++ (y.map (fun p => Sum.inr (Sum.inl p)) ++
      z.map (fun q => Sum.inr (Sum.inr q)))).filterMap Sum.getLeft? = x := by
  have h : (y.map (fun p => Sum.inr (Sum.inl p)) ++
      z.map (fun q => Sum.inr (Sum.inr q))).filterMap (@Sum.getLeft? A (B ⊕ C)) = [] := by
    rw [List.filterMap_append,List.filterMap_map,List.filterMap_map]
    exact List.append_eq_nil_iff.mpr ⟨List.filterMap_eq_nil_iff.mpr (fun _ _ => rfl),
      List.filterMap_eq_nil_iff.mpr (fun _ _ => rfl)⟩
  rw [List.filterMap_append,h,List.append_nil,List.filterMap_map]
  exact List.filterMap_some

namespace Hit

variable (u : Hit)

theorem calls : u.z.calls = u.b.taskList.map (fun q => (u.child q).a) := by
  rw [Route.calls,u.program]
  unfold ordinary Family.ordinary
  erw [Stages.chain_requests,onlyFirst,
    GI.Position.Batches.Context.Corrections.gatherOver_requests (D := u.b.x.N.D) u.b.E,List.filterMap_map]
  have e : u.b.x.a.lower u.b.i ∘ u.issue = fun q => some (u.child q).a :=
    funext u.lower
  change u.b.taskList.filterMap (u.b.x.a.lower u.b.i ∘ u.issue) = _
  rw [e]
  exact congrFun (List.filterMap_eq_map (f := fun q => (u.child q).a)) _

theorem output_eq : u.z.output = u.output := by
  rw [Route.output,Route.result,u.program]

end Hit

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

