module

public import GIMachine.Window.Option
public import GIMachine.Window.Wire
public import GIMachine.Window.Cost

@[expose] public section

/-!
# Reading a valid serialized string answer

Validity of each table identifies its forward and inverse arrays
with the two directions of the denoted permutation. The last field
of the response is unit and contributes no symbols.
-/

namespace GI.RAM.Window

open GI.Faithful GI.Faithful.Window GI.Faithful.Window.Closed
open Stacks GraphIso GraphIso.Cost

theorem wire_valid {n : ℕ} {p : PermData} (hp : p.Valid n) :
    Compiler.wire Ty.perm p = both (p.denote n) := by
  exact (congrArg (Compiler.wire Ty.perm) (PermData.eq_ofPerm_denote hp)).trans
    (wire_perm _)

theorem wire_valid_list {n : ℕ} {ps : GensData} (hp : ps.AllValid n) :
    Compiler.wire Ty.gens ps = tagged 10 both (ps.map (PermData.denote n)) := by
  have he : ps = (ps.map (PermData.denote n)).map PermData.ofPerm := by
    rw [List.map_map]
    exact (List.map_id ps).symm.trans (List.map_congr_left (l := ps) (f := id)
      (g := PermData.ofPerm ∘ PermData.denote n)
      (fun p h => PermData.eq_ofPerm_denote (hp p h)))
  exact (congrArg (Compiler.wire Ty.gens) he).trans (wire_gens _)

theorem wire_some (q : Task) (c : CosetData Ty.unit) (hp : Bridge.Proper q (some c)) :
    Compiler.wire outputType (some c) = Codec.nat.put 9 ++
      fields (c.1.denote q.n) (c.2.gens.map (PermData.denote q.n)) := by
  rw [Bridge.Proper,AnsOK] at hp
  change Codec.nat.put 9 ++ Compiler.wire (Ty.coset Ty.unit)
    (c.1,c.2.degree,c.2.gens,c.2.data) = _
  rw [wire_pair,wire_valid hp.1,wire_pair,wire_pair,wire_valid_list hp.2.2.1.1,
    hp.2.1,wire_nat,show Compiler.wire .unit c.2.data = [] from rfl,List.append_nil]
  rfl

theorem convert_reply (q : Task) (a : AnswerData Ty.unit)
    (hp : Bridge.Proper q a) (hs : Bridge.Short q a)
    (s : State) (w : Bits) (h : s.reg 0 = Compiler.wire outputType a ++ w) (hd : ready s) :
    RunsTo readReply s ((s.set 0 w).set 1 (q.respond (Bridge.decode q a) ++ s.reg 1))
      (1200 * (q.n+1)^5) := by
  cases a with
  | none =>
    have hu : 0 < (q.n+1)^5 := by positivity
    exact (absent_run s w h).mono (by omega)
  | some c =>
    rw [wire_some q c hp,List.append_assoc] at h
    have hm := hs c rfl
    exact (readReply_some _ _ s w h hd).mono (conversion_bound _ (by rwa [List.length_map]))

theorem convert_output (q : Task) (s : State) (w : Bits) (h : s.reg 0 = finish q ++ w)
    (hd : ready s) :
    RunsTo readReply s ((s.set 0 w).set 1 (q.respond (Bridge.algorithm.run q).1 ++ s.reg 1))
      (1200 * (q.n+1)^5) :=
  convert_reply q (output q) (proper q).1 (proper q).2 s w h hd

end GI.RAM.Window
