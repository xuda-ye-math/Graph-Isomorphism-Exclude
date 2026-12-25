module

public import GIMachine.Quartic.Solvable.Branch.Merge
public import GIMachine.Quartic.Solvable.Branch.Representatives

@[expose] public section

/-!
# Translating all subgroup answers

Each frame contains one reply on the restricted group. Its ambient
representative is multiplied on the right by the corresponding
transversal element. An empty answer contributes one failure tag.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Branch

open Formula Image LabelStack
open GI.FiniteAlgebra.Dispatch (Result)

def lifted (F : Frame) (s : List F.N.G)
    (z : F.N.G → Option (GeneratorCoset (listGroup s))) (w : F.N.G) :=
  Result.shift (listGroup s).subtype w (z w)

def batch (F : Frame) (s ws : List F.N.G) (z : F.N.G → Option (GeneratorCoset (listGroup s))) :=
  frames (fun w => reply (F.restrict s).act (z w)) ws

variable {α : Type} {Γ : Context α} {F : α → Frame} {s ws : ∀ a, List (F a).N.G}
    (z : ∀ a, (F a).N.G → Option (GeneratorCoset (listGroup (s a))))
    (hn : Num Γ (fun a => (F a).n))
    (hw : PermList Γ (fun a => (ws a).map (F a).act))
    (hz : Word Γ (fun a => batch (F a) (s a) (ws a) (z a)))

include hn hw hz

set_option maxHeartbeats 500000 in
theorem translate :
    Word Γ (fun a => frames (reply (F a).act) ((ws a).map (lifted (F a) (s a) (z a)))) := by
  let k := fun a => (ws a).length
  have g : Selection.Gens Γ F ws := hw
  have hr := entry (w := fun a w => reply ((F a).restrict (s a)).act (z a w)) (l := ws) hz
  apply frames_map (F := F) (l := ws) (fun a => lifted (F a) (s a) (z a)) g.count
  exact shift (Γ := Γ.bindFin k) (n := fun t => (F t.1).n)
    (G := fun t => (F t.1).N.G) (H := fun t => listGroup (s t.1))
    (fun t => (F t.1).act) (fun t => (listGroup (s t.1)).subtype)
    (fun t => (ws t.1).get t.2) (fun t => z t.1 ((ws t.1).get t.2))
    (hn.liftFin k) (g.entry hn) hr

theorem gather :
    Word Γ (fun a => reply (F a).act
      (GeneratorCoset.merge ((ws a).map (lifted (F a) (s a) (z a))))) :=
  merge (F := F) _ hn (translate (F := F) (s := s) (ws := ws) z hn hw hz)

end GI.RAM.First.Quartic.Inflation.Solvable.Branch
