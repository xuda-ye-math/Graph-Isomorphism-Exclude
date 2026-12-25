module

public import GIMachine.Quartic.Solvable.Multiplicative.Power
public import GIMachine.First.Atom.Prime.Arithmetic
public import GIMachine.First.Restrict.Keep

@[expose] public section

/-!
# Small factors as counted lists

Only the primes up to the permutation degree enter the image exponent.
Keep their original order and compute with lists of factors rather than
expanding a product into unary notation.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative

open Formula Image Atom GI.FiniteAlgebra.Transport

variable {α β : Type} {Γ : Context α} {Δ : Context β} {n : α → ℕ}

theorem get_word {w : ∀ a, Fin (n a) → Bits}
    (hw : Word (Γ.bindFin n) (fun z => w z.1 z.2))
    (i : ∀ a, Fin (n a)) (hi : Num Γ (fun a => (i a).val)) :
    Word Γ (fun a => w a (i a)) := by
  apply (hi.add (Num.const Γ 1)).ones.letWord
  apply hw.pull (fun a => ⟨a,i a⟩) id
  rintro (_|_) _ <;> rfl

def extend {e : β → α} (inc : Inclusion Γ Δ e) (n : α → ℕ) :
    Inclusion (Γ.bindFin n) (Δ.bindFin (fun b => n (e b)))
      (fun z => ⟨e z.1,z.2⟩) :=
  ⟨Option.map inc.port,by
    rintro (_|i) _
    · rfl
    · exact inc.value i _⟩

theorem values {l : α → List ℕ} (hl : Word Γ (fun a => Codec.nat.list.put (l a))) :
    Num (Γ.bindFin (fun a => (l a).length)) (fun z => (l z.1).get z.2) :=
  Restrict.get_num (xs := fun z : Σ a, Fin (l a).length => l z.1)
    (hl.liftFin _) (i := Sigma.snd) (Num.finIndex Γ _)

theorem map_nats {A : α → Type} (l : ∀ a, List (A a)) (f : ∀ a, A a → ℕ)
    (hl : Num Γ (fun a => (l a).length))
    (hf : Num (Γ.bindFin (fun a => (l a).length)) (fun z => f z.1 ((l z.1).get z.2))) :
    Word Γ (fun a => Codec.nat.list.put ((l a).map (f a))) := by
  have body := Restrict.map_fields_word (l := l) (f := f) hl hf
  exact (hl.congr (n := fun a => ((l a).map (f a)).length)
    (fun _ => (List.length_map _).symm)).put.append body

theorem prime_bit (hn : Num Γ n) : Num Γ (fun a => bit (n a).Prime) := by
  let w := fun a => if n a = 0 then 1 else n a
  have hw : Num Γ w := hn.iteEq (Num.const Γ 0) (Num.const Γ 1) hn
  have hd := Prime.factor hw fun a => by unfold w; split <;> omega
  apply ((Num.const Γ 2).iteLe hn (hd.iteEq hn (Num.const Γ 1) (Num.const Γ 0))
    (Num.const Γ 0)).congr
  intro a
  rw [Nat.prime_def_minFac]
  split
  · rename_i ha
    rw [and_iff_right ha,show w a = n a from ite_eq_right (by omega)]
    split
    · exact (bit_true ‹_›).symm
    · exact (bit_false ‹_›).symm
  · exact (bit_false (fun h => ‹¬ 2 ≤ n a› h.1)).symm

private theorem filtered (l : List ℕ) :
    l.filter (fun r => decide r.Prime) = l.flatMap (fun r => if r.Prime then [r] else []) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.filter_cons,List.flatMap_cons]
    by_cases h : x.Prime <;> simp [h,ih]

theorem primes (hn : Num Γ n) : Word Γ (fun a => Codec.nat.list.put (smallPrimes (n a))) := by
  let l := fun a => List.range (n a+1)
  let f : ℕ → List ℕ := fun r => if r.Prime then [r] else []
  have hl : Num Γ (fun a => (l a).length) :=
    (hn.add (Num.const _ 1)).congr fun _ => List.length_range.symm
  have hi : Num (Γ.bindFin (fun a => (l a).length)) (fun z => (l z.1).get z.2) :=
    (Num.finIndex Γ _).congr fun z => by simp [l]
  have hp := prime_bit hi
  have size := Num.sumFin hl (f := fun a i => (f ((l a).get i)).length) (hp.congr (by
    intro z
    dsimp only [f]
    split
    · exact bit_true ‹_›
    · exact bit_false ‹_›))
  have count : Num Γ (fun a => (smallPrimes (n a)).length) := by
    apply size.congr
    intro a
    rw [smallPrimes,filtered,List.length_flatMap,← Fin.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map (l a) (fun i => (f i).length))
  have data := Restrict.flatMap_word (l := l) (f := fun _ r => fields (f r)) hl
    ((Word.iteEq hp (Num.const _ 1) hi.put (Word.const _ [])).congr (by
      intro z
      dsimp only [f]
      simp only [bit_eq]
      split
      · rw [fields_cons,fields_nil,List.append_nil]
      · rfl))
  apply (count.put.append data).congr
  intro a
  change _ = Codec.nat.put _ ++ (smallPrimes (n a)).flatMap Codec.nat.put
  rw [smallPrimes,filtered,List.flatMap_assoc]
  rfl

theorem Data.pow_list {H : α → Type} [∀ a, Group (H a)] {encode : ∀ a, H a → Bits}
    (D : Data Γ H encode) (x : ∀ a, H a) (l : α → List ℕ)
    (hx : Word Γ (fun a => encode a (x a))) (hl : Word Γ (fun a => Codec.nat.list.put (l a))) :
    Word Γ (fun a => encode a (x a ^ (l a).prod)) :=
  D.pow_prod x l hx (Restrict.count_num hl) (values hl)

end GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative
