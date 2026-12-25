module

public import Isomorphism.LogSquared.ReplayRAM.AssemblyPost

@[expose] public section

/-! # A tagged projection followed by zero or one faithful calls -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

open GI.RAM.Formula GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful GI.Faithful.Ordinary GI.Bound
open GI.LogSquared.Wide
open GI.LogSquared.Wide.Wire (Family Projections Projector Responses WholeJob Site Phase)
namespace Assembly

variable {c : Rules} {w e : ℕ} (S : Assembly c w e)

def decorated (a : ℕ) (y : Phase) : Script :=
  (true :: true :: (projection y).1, (projection y).2) ::
    (y.dispatch.requests y.f).map (marked a y.f)


variable {α : Type} {Γ : Formula.Context α} {v : α → Visit}
    {j : ∀ i, Mid c w e (v i)}

theorem decorated_play {y : α → Phase} {a : α → ℕ} (ha : Num Γ a)
    (hw : Word Γ (fun i => (y i).question)) :
    Plays Γ (fun i => decorated (a i) (y i)) (fun i => (y i).result) := by
  have req := (Word.const Γ [true,true]).append
    (ShortRead.Second.project_word (r := fun i => (y i).r) (m := fun i => (y i).m) hw)
  have packet := (ShortRead.Second.read_question (r := fun i => (y i).r)
    (m := fun i => (y i).m) hw).2
  have start := Plays.ask req (fun i => (y i).r.topReply (y i).z)
  apply start.bind (r := fun i =>
    ((y i).dispatch.requests (y i).f).map (marked (a i) (y i).f)) (v := fun i => (y i).result)
  intro β g top
  exact post (fun i => (y (g i)).h) (fun i => (y (g i)).f) (a ∘ g) (ha.reindex g)
    (fun i => (y (g i)).z) (fun i => (y (g i)).good) (packet.reindex g) top

def cell (x : Visit) (p : Mid c w e x) (z : Row x p) : Bits × Bits :=
  (ShortRead.Second.question p.val.measure z.val,z.val.wireReply (S.ans x p z))

def tags (x : Visit) (p : Mid c w e x) (z : Row x p) :=
  (S.script x p z).map (describe S.source x)

theorem playCell (z : ∀ i, Row (v i) (j i))
    (ha : Num Γ (fun i => (v i).j.degree))
    (hw : Word Γ (fun i => (S.cell (v i) (j i) (z i)).1)) :
    Plays Γ (fun i => S.tags (v i) (j i) (z i))
      (fun i => (S.cell (v i) (j i) (z i)).2) := by
  apply (decorated_play (y := fun i => S.phase (v i) (j i) (z i)) ha hw).congr
  · intro i
    erw [tags,script,requests,List.map_cons,List.map_map]
    rfl
  exact fun i => (site (v i) (j i) (z i)).same S.proj S.f e

end Assembly

end GI.LogSquared.Replay
end
