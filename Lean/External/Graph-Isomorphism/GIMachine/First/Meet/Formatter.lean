module

public import GIMachine.First.Meet.Ambient
public import GIMachine.First.Compress.Interface
public import GIMachine.First.Seed.Projection

@[expose] public section

/-!
# Request and response words of a one-block meet

The formatter makes an explicit decision bit. Only a positive bit is
followed by a request. On the return path, dropping the block point
precedes the ordinary compression of the generator list.
-/

namespace GI.RAM.First.Meet

open GI.Tables GI.Faithful Formula

variable {G : Type} [Group G] {d p : ℕ}

def tag (a : Option (GeneratorCoset (Perm p))) := (Payload.cosetCodec p).option.put a

def ask (a t : Bits) : Bits :=
  let p := field t 0
  let b := Restrict.dropCell p a
  if a.headD false then
    if b.headD false then
      true :: (Codec.nat.put (p+1) ++
        (ambientBits p (field t 1) (afterFields t 2) ++ (pad p a.tail ++ pad p b.tail)))
    else [false]
  else [false]

def recover (a t : Bits) : Bits :=
  if a.headD false then true :: strip (field t 0) a.tail else [false]

def packet (R : Numbered d p G) (a b : GeneratorCoset G) : Bits :=
  Compress.raw ((Wreath.generators 1 (addAuxiliary R (noExtra d)).gens).map (padded R))
    (a.project (expand R)) (b.project (expand R))

theorem ask_empty (t a : Bits) : ask ([false] ++ a) t = [false] := rfl

theorem ask_missing (R : Numbered d p G) (t : Tables.Input G)
    (a : GeneratorCoset (Perm p)) :
    ask (tag (some a) ++ [false]) (t.packet R).encode = [false] := by
  have e := Restrict.skips_cell p (some a) [false]
  unfold ask tag
  rw [header_p]
  dsimp only
  rw [e]
  rfl

theorem ask_exact (R : Numbered d p G) (t : Tables.Input G) (a b : GeneratorCoset G) :
    ask (tag (some (a.project R.action)) ++ tag (some (b.project R.action))) (t.packet R).encode =
      true :: packet R a b := by
  have e := Restrict.skips_cell p (some (a.project R.action)) (tag (some (b.project R.action)))
  change Restrict.dropCell p (tag (some (a.project R.action)) ++ _) = _ at e
  have right := pad_eq (linked_expand R b) []
  rw [List.append_nil] at right
  have degree : 1+1*(p+(noExtra d).degree) = p+1 := (extends_expand R a.rep).degree
  unfold ask
  rw [header_p,header_x]
  dsimp only
  rw [e,ambient_eq]
  change true :: (Codec.nat.put (p+1) ++ (_ ++ (pad p
    ((Payload.cosetCodec p).put (a.project R.action) ++ tag (some (b.project R.action))) ++
    pad p ((Payload.cosetCodec p).put (b.project R.action))))) = _
  rw [pad_eq (linked_expand R a),right,← degree]
  rfl

theorem recover_exact (R : Numbered d p G) (t : Tables.Input G)
    (z : Option (GeneratorCoset (Source d G))) :
    recover (tag (z.map (GeneratorCoset.project (padded R)))) (t.packet R).encode =
      tag (z.map (GeneratorCoset.project (reduce R))) := by
  cases z with
  | none => rfl
  | some z =>
    have e := strip_eq (linked_reduce R z) []
    rw [List.append_nil] at e
    unfold recover
    rw [header_p]
    exact congrArg (List.cons true) e

theorem compact_exact (R : Numbered d p G) (z : Option (GeneratorCoset (Source d G))) :
    Window.compact (z.map (GeneratorCoset.project (reduce R))) =
      (shrink R (z.map (GeneratorCoset.project (project d G)))).map
        (GeneratorCoset.project R.action) := by
  cases z with
  | none => rfl
  | some z =>
    simp only [Window.compact,shrink,Option.map_some,GeneratorCoset.project,Fibers.compress_map,
      List.map_map]
    rfl

end GI.RAM.First.Meet
