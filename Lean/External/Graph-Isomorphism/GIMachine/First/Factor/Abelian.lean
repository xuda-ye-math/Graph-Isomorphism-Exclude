module

public import GIMachine.First.Atom.Grow.Closure

@[expose] public section

/-!
# Commutativity from the ordered visible generators

All generator commutators are computed on the numbered domain.
The test is whether their generated subgroup is trivial.
-/

namespace GI.RAM.First.Factor

open GI.Faithful Formula

structure Test where
  n : ℕ
  gens : List (Perm n)

namespace Test

def wire (t : Test) := Codec.nat.put t.n ++ (Codec.permutation t.n).list.put t.gens

def abelian (t : Test) := Service.trivial (NormalList.commutators t.gens t.gens)

def output (t : Test) := t.abelian :: t.wire

theorem word : Word (Restrict.single wire) output := by
  have h := Restrict.input wire
  have n : Num (Restrict.single wire) Test.n :=
    h.headField.congr (fun _ => field_zero _ _)
  have gs : Image.PermList (Restrict.single wire) Test.gens :=
    (h.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)
  have b := Atom.Grow.isTrivial (gs.commutators gs n) n
  apply (Word.iteEq b (Num.const _ 1) ((Word.bit _ true).append h)
    ((Word.bit _ false).append h)).congr
  intro t
  change (if Image.bit t.abelian = 1 then [true] ++ t.wire else [false] ++ t.wire) = _
  cases e : t.abelian <;> simp [output,e]

theorem program :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) (t : Test) (x : State), high k x →
      RunsTo (P k) (x.set 0 t.wire) (x.set 0 t.output) (A*(t.wire.length+1)^b) :=
  Restrict.single_program word

end Test

end GI.RAM.First.Factor
