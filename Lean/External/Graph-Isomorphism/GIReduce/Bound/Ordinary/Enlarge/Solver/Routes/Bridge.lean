module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Registered
public import GIReduce.Bound.Height.Routes.Visited

@[expose] public section

/-!
# Short questions at mixed scopes

Local computation uses the current frame. Recursive calls start in
the original scope, which can be larger. A bridge is used only in
the forward direction, to promote a local short question.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Bound

variable {d : ℕ} {j u : Internal d} (R : Frame j) (F : Frame u) (C c : Rules)

abbrev Bridge := ∀ z : F.Request c, R.Allowed C z.val

theorem Scope.bridge {p : Monomial} (s : R.Scope F p) : R.Bridge F (c.atRoot p) c :=
  fun z => s.allowed c z.property

theorem self_bridge : F.Bridge F c c := fun z => z.property

end GI.Faithful.Ordinary.Frame

namespace GI.Faithful.Ordinary.Frame.Bridge

open GI.Bound GI.Tasks

variable {d : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u} {C c : Rules}
    (B : R.Bridge F C c) {α : Type*} (p : F.ShortProgram c α)
    (f : R.ShortAnswers C)

def up (z : F.Request c) : R.Request C := ⟨z.val,B z⟩

def see : F.ShortAnswers c := fun z => f (B.up z)

def lift : R.ShortProgram C α := Query.reindex B.up p

theorem run : (B.lift p).run f = p.run (B.see f) := Query.reindex_run B.up f p

theorem requests : (B.lift p).requests f = (p.requests (B.see f)).map B.up :=
  Query.reindex_requests B.up f p

theorem cost : (B.lift p).localCost f = p.localCost (B.see f) := Query.reindex_cost B.up f p

theorem length : ((B.lift p).requests f).length = (p.requests (B.see f)).length := by
  rw [B.requests,List.length_map]

theorem valid {β : Type} (t : F.ShortProgram c β) (hf : ValidShort f (B.lift t)) :
    ValidShort (B.see f) t := by
  unfold ValidShort at hf
  rw [B.requests] at hf
  exact fun z hz => hf (B.up z) (List.mem_map.mpr ⟨z,hz,rfl⟩)

include B in
theorem trans {v : Internal d} {H : Frame v} {w : Rules}
    (D : F.Bridge H c w) : R.Bridge H C w := fun z => B (D.up z)

end GI.Faithful.Ordinary.Frame.Bridge
