module

public import GIMachine.First.Cap.Log
public import GIMachine.First.Layer.Mark

@[expose] public section

/-!
# The two polynomial computations around the uncapped power

The leading fields initially contain the degree and the size of the
original packet including its fixed margin. The rest of the record
is preserved literally by both formulas.
-/

noncomputable section

namespace GI.RAM.First.Cap

open Formula Restrict Level

structure Data where
  degree : ℕ
  size : ℕ
  rest : Bits

namespace Data

variable (x : Data)

def suffix := Codec.nat.put x.size ++ x.rest

def query := Codec.nat.put x.degree ++ x.suffix

def index := Codec.nat.put ((Scales.mk x.degree).r^2) ++ x.suffix

def expanded := Codec.nat.put (Scales.mk x.degree).P ++ x.suffix

def limit (a : ℕ) := (Scales.mk x.degree).P^(a+1) * x.size^(a+1)

def result (a : ℕ) := Codec.nat.put (x.limit a) ++ x.rest

theorem index_word : Word (single query) index := by
  have old := input query
  have num : Num (single query) degree := old.headField.congr (fun _ => field_zero _ _)
  have tail : Word (single query) suffix :=
    (old.afterFields (Num.const _ 1)).congr (fun _ => after_one _ _)
  exact (square num).put.append tail

theorem result_word (a : ℕ) : Word (single expanded) (fun x => x.result a) := by
  have old := input expanded
  have hP : Num (single expanded) (fun x => (Scales.mk x.degree).P) :=
    old.headField.congr (fun _ => field_zero _ _)
  have tail : Word (single expanded) suffix :=
    (old.afterFields (Num.const _ 1)).congr (fun _ => after_one _ _)
  have hN : Num (single expanded) size := tail.headField.congr (fun _ => field_zero _ _)
  have last : Word (single expanded) rest :=
    (tail.afterFields (Num.const _ 1)).congr (fun _ => after_one _ _)
  exact ((fixed_power hP (a+1)).mul (fixed_power hN (a+1))).put.append last

end Data

def beforePower := Level.compile Data.index_word

def afterPower (a : ℕ) := Level.compile (Data.result_word a)

end GI.RAM.First.Cap
