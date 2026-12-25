module

public import GIMachine.First.Image.Iterate

@[expose] public section

/-!
# A numbered first-factor machine

One program works for all image tasks, price functions and save areas.
Its input consists of the threshold, the permutation degree and the
compressed generators. Its output keeps the degree and replaces the
list by the exact generators along the terminating descent.
-/

namespace GI.RAM.First.Image.Factor

open Formula Tables Tables.Fixed

structure Request where
  d : ℕ
  k : ℕ
  x : ImageTask d k
  r : Rates
  t : Rates

variable (a : Request)

def input := Codec.nat.put (SplitWork.threshold a.x) ++
  (Codec.nat.put a.x.b ++ (Codec.permutation a.x.b).list.put (a.x.gens.map a.x.P.subtype))

def output :=
  let F := ((splitter a.r a.t a.d a.k).finder.choose a.x).1
  Codec.nat.put a.x.b ++ (Codec.permutation a.x.b).list.put (F.gens.map a.x.P.subtype)

theorem data : Data (Restrict.single input) Request.x := by
  have h := Restrict.input input
  refine ⟨(h.field (Num.const _ 1)).congr ?_,h.headField.congr ?_,
    (h.afterFields (Num.const _ 2)).congr ?_⟩
  · intro a
    rw [input,field_succ,field_zero]
  · intro a
    rw [input,field_zero]
  · intro a
    rw [input,Restrict.after_succ,Restrict.after_one]

theorem word (hf : First.Atom.Finder) : Word (Restrict.single input) output :=
  data.size.put.append (data.first hf Request.r Request.t)

theorem length : (input a).length+1 ≤ (SplitWork.threshold a.x+2)^8 := by
  let n := SplitWork.threshold a.x+2
  have hn : 2 ≤ n := Nat.le_add_left _ _
  have h := SplitWork.degree a.x
  have h₁ : SplitWork.threshold a.x+1 ≤ n := by unfold n; omega
  have h₂ : a.x.b+1 ≤ n := by unfold n; omega
  have hg : (a.x.gens.map a.x.P.subtype).length ≤ n^2 := by
    rw [List.length_map]
    exact a.x.length.trans (Nat.pow_le_pow_left (by omega) _)
  have hb := Size.list (Codec.permutation a.x.b) (a.x.gens.map a.x.P.subtype)
    hn hg (by decide : 1 ≤ 2) (fun g _ => Size.permutation h₂ g)
  rw [input,List.length_append,List.length_append,Codec.nat_length,Codec.nat_length]
  exact Size.plus hn (Size.plus hn (Size.one h₁) (Size.plus hn (Size.one h₂) hb))
    (Size.one (show 1 ≤ n by omega))

theorem program (hf : First.Atom.Finder) :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) (a : Request) (u : State), high k u →
      RunsTo (P k) (u.set 0 (input a)) (u.set 0 (output a))
        (A * (SplitWork.threshold a.x+2)^b) := by
  obtain ⟨P,A,b,run⟩ := Restrict.single_program (word hf)
  refine ⟨P,A,8*b,?_⟩
  intro k a u hh
  rw [Nat.pow_mul]
  exact (run k a u hh).mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (length a) _))

end GI.RAM.First.Image.Factor
