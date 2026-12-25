module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Replay.Fields

@[expose] public section

/-!
# Appending a child reply to precisely the suspended caller
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay

open Formula Image

universe u

def entry (v h p : Bits) : Bits := wrap v ++ (wrap h ++ p)

def pop (p w : Bits) :=
  if p.length = 0 then Codec.nat.put 0 ++ w
  else Codec.nat.put 1 ++ entry (part p) (more (part (rest p)) w) (rest (rest p))

def update (a d : Bits) :=
  if field d 0 = 0 then pop (rest (rest a)) (body d)
  else Codec.nat.put 1 ++ entry (body d) (receipts []) a

namespace Machine

variable {X : Type u} (M : Machine X) {r x : X}

def command (x : X) : List X → Bits
  | [] => Codec.nat.put 0 ++ M.answer x
  | y :: _ => Codec.nat.put 1 ++ M.input y

def log (seen : List X) := receipts (seen.map M.answer)

variable {M}

def Trail.word {x : X} (s : M.Trail r x) : Bits := match s with
  | .root => []
  | @push _ _ _ a _ seen _ _ prev => entry (M.input a) (M.log seen) prev.word

def Frame.word (s : M.Frame r) : Bits := entry (M.input s.node) (M.log s.seen) s.trail.word

def encode : Option (M.Frame r) → Bits
  | none => Codec.nat.put 0 ++ M.answer r
  | some s => Codec.nat.put 1 ++ s.word

theorem Trail.pop (s : M.Trail r x) : Replay.pop s.word (M.answer x) = encode s.resume := by
  cases s with
  | root => rfl
  | @push a b seen rest cut prev =>
    have hp : (entry (M.input a) (M.log seen) prev.word).length ≠ 0 := by
      simp [entry,wrap,Codec.nat_length]
    rw [Replay.pop,Trail.word,ite_eq_right hp]
    simp only [Trail.resume,encode,Frame.word,entry,
      part_wrap,rest_wrap,log,more_receipts,List.map_append,List.map_singleton]

theorem Frame.update (s : M.Frame r) :
    Replay.update s.word (M.command s.node s.todo) = encode s.enter := by
  cases s with
  | mk x seen todo cut trail =>
    cases todo with
    | nil =>
      simp only [Replay.update,command,field_zero,ite_eq_left,Frame.word,entry,rest_wrap,body_tag]
      exact trail.pop
    | cons y ys =>
      simp only [Replay.update,command,field_zero,one_ne_zero,body_tag]
      rfl

end Machine
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay

