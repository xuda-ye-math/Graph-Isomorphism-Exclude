module

public import GIMachine.Quartic.Aligned.Joined.Control
public import GIMachine.Quartic.Aligned.Common.Response
public import GIMachine.First.Joint.Lift.Ambient

@[expose] public section

/-!
# Restoring a paired answer on the visible permutation domain

The same permutation acts in the two halves. The right translation
is applied only to the representative. Recompression occurs after
doubling, exactly as in the structural return map.
-/

namespace GI.RAM.QuarticJoined

open Formula First First.Image GI.Faithful GI.Tables
open GI.RAM.Quartic.Aligned.Common

namespace Diagonal

variable {t : ℕ}

def copy (g : Perm t) := Lift.block t t (g,g)

def encode (z : Answer (Perm t)) : Bits :=
  (Payload.cosetCodec t).option.put z

def input (b : Perm (t+t)) (z : Answer (Perm t)) :=
  Driver.frame (Codec.nat.put t) ++ (Driver.frame ((Codec.permutation (t+t)).put b) ++ encode z)

noncomputable def transform (b : Perm (t+t)) (z : Answer (Perm t)) : Answer (Perm (t+t)) :=
  z.map fun w => ⟨compressGenerators (w.generators.map copy),copy w.rep * b⟩

theorem identity (z : Answer (Perm t)) : encode z = response (MonoidHom.id _) z := by
  cases z with
  | none => rfl
  | some w =>
    rw [response_some]
    simp only [MonoidHom.coe_id,List.map_id,id_eq]
    rfl

variable {α : Type} {Γ : Context α} {n : α → ℕ} {g : ∀ a, Perm (n a)}
    {l : ∀ a, List (Perm (n a))} {b : ∀ a, Perm (n a+n a)}

theorem copy_table (hn : Num Γ n) (hg : Scan.Table Γ g) :
    Scan.Table Γ (fun a => copy (g a)) :=
  Atom.Pointwise.join_table hn hn hg hg (fun _ => Lift.left _) (fun _ => Lift.right _)

theorem copy_list (hn : Num Γ n) (hl : PermList Γ l) :
    PermList Γ (fun a => (l a).map copy) :=
  Atom.Probe.mapTables (l := l) (fun _ => copy) hl.count
    (copy_table (hn.liftFin _) (hl.entries hn))

theorem transform_some (w : ∀ a, GeneratorCoset (Perm (n a))) (hn : Num Γ n)
    (hb : Scan.Table Γ b) (hw : Word Γ (fun a => encode (some (w a)))) :
    Word Γ (fun a => encode (transform (b a) (some (w a)))) := by
  obtain ⟨hl,ht⟩ := split_list (fun a => (w a).generators)
    (fun a => (Codec.permutation (n a)).put (w a).rep) hn (hw.drop (Num.const _ 1))
  have h := (copy_list hn hl).compressed (hn.add hn)
  have j := (copy_table hn (g := fun a => (w a).rep) ht).mul hb (hn.add hn)
  exact (Word.const _ [true]).append (Word.append h j)

theorem transform_word (z : ∀ a, Answer (Perm (n a)))
    (hu : Word Γ (fun a => input (b a) (z a))) :
    Word Γ (fun a => encode (transform (b a) (z a))) := by
  obtain ⟨hn,hv⟩ := Fields.split (w := fun a => Codec.nat.put (n a))
    (tail := fun a => Driver.frame ((Codec.permutation (n a+n a)).put (b a)) ++ encode (z a)) hu
  obtain ⟨hb,hw⟩ := Fields.split (w := fun a => (Codec.permutation (n a+n a)).put (b a))
    (tail := fun a => encode (z a)) hv
  have he := response_empty (ρ := fun a => MonoidHom.id (Perm (n a))) (w := z)
    (hw.congr (fun a => identity (z a)))
  apply cases_word (P := fun a => z a = none) he
  · apply (Word.const _ [false]).congr
    intro a
    rw [a.property]
    rfl
  let e := @Subtype.val α (fun a => ¬z a = none)
  let w := fun a : {a // ¬z a = none} => (z a.val).get (Option.ne_none_iff_isSome.mp a.property)
  have hy (a : {a // ¬z a = none}) : some (w a) = z a.val := Option.some_get _
  have h' := (hw.reindex e).congr (fun a => congrArg encode (hy a).symm)
  exact (transform_some w ((nat_num hn).reindex e) (b := fun a => b (e a))
    (hb.reindex e) h').congr (fun a => congrArg (fun u => encode (transform (b (e a)) u)) (hy a))

end Diagonal
end GI.RAM.QuarticJoined
