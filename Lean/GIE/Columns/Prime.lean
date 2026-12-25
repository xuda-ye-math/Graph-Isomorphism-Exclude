module

public import GIE.Columns.Test
public import GIE.Transport.Series
public import GIE.Machine.First
public import GIMachine.Quartic.Solvable.Multiplicative.Arithmetic

@[expose] public section

/-! # A single small prime for both input supports -/

noncomputable section
namespace GIE.Columns

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.FiniteAlgebra GIE.Transport GIE.Wire

variable {α : Type} {Γ : Context α} {n m u p : α → ℕ}

open scoped Classical
variable {v : α → ℕ} {A B : ∀ i, Support (u i)}

def acceptable {u : ℕ} (v : ℕ) (A B : Support u) (p : ℕ) : Prop :=
  ∃ _ : Fact p.Prime, Sieve v A.family B.family p

theorem safe_bit [∀ i, Fact (p i).Prime] (hv : Num Γ v) (hu : Num Γ u) (hp : Num Γ p)
    (ha : Listed Γ A) (hb : Listed Γ B) :
    Num Γ (fun i => bit (Sieve (v i) (A i).family (B i).family (p i))) := by
  have test (D : ∀ i, Support (u i)) (h : Listed Γ D) :=
    pass_bit (Γ := Γ.bindFin u) (p := fun z => p z.1) (u := fun z => u z.1)
      (A := fun z => D z.1) (hp.liftFin u) (hu.liftFin u) (h.liftFin u) (Num.finIndex Γ u)
  have all := bit_forall (q := fun i j =>
    passes (ZMod (p i)) (A i).family (List.finRange (u i)) j.val ∧
    passes (ZMod (p i)) (B i).family (List.finRange (u i)) j.val)
    hu (bit_and (test A ha) (test B hb))
  have large : Num Γ (fun i => bit (v i < p i)) := by
    apply (hp.iteLe hv (Num.const _ 0) (Num.const _ 1)).congr
    intro i
    split
    · exact (bit_false (Nat.not_lt.mpr ‹_›)).symm
    · exact (bit_true (Nat.lt_of_not_ge ‹_›)).symm
  apply (bit_and large all).congr
  intro i
  exact congrArg bit (propext ⟨fun h => ⟨h.1,fun j hj => h.2 ⟨j,hj⟩⟩,
    fun h => ⟨h.large,fun j => h.safe j j.2⟩⟩)

theorem acceptable_bit (hv : Num Γ v) (hu : Num Γ u) (hp : Num Γ p)
    (ha : Listed Γ A) (hb : Listed Γ B) :
    Num Γ (fun i => bit (acceptable (v i) (A i) (B i) (p i))) := by
  unfold Formula.Num
  apply cases_word (GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative.prime_bit hp)
  · let f := @Subtype.val α (fun i => (p i).Prime)
    let : ∀ i, Fact ((p ∘ f) i).Prime := fun i => ⟨i.2⟩
    have h := safe_bit (A := fun i => A (f i)) (B := fun i => B (f i))
      (hv.reindex f) (hu.reindex f) (hp.reindex f) (Word.reindex ha f) (Word.reindex hb f)
    exact Num.congr h fun i => congrArg bit (propext ⟨fun e => ⟨⟨i.2⟩,e⟩,
      fun ⟨_,e⟩ => e⟩)
  · apply Num.congr (Num.const _ 0)
    exact fun i => (bit_false (fun ⟨h,_⟩ => i.2 h.out)).symm

def candidates {u : ℕ} (v : ℕ) (A B : Support u) :=
  primeCap v (max A.family.card B.family.card) (2*(u+1))+1

theorem hit {u : ℕ} (v : ℕ) (A B : Support u) :
    ∃ i : Fin (candidates v A B), acceptable v A B i.val := by
  obtain ⟨p,h,ok⟩ := chooseSieve v A.family B.family
  exact ⟨⟨p,Nat.lt_succ_of_le h⟩,ok⟩

def fieldPrime {u : ℕ} (v : ℕ) (A B : Support u) : ℕ :=
  (Machine.first (hit v A B)).val

theorem good {u : ℕ} (v : ℕ) (A B : Support u) : acceptable v A B (fieldPrime v A B) :=
  Machine.first_hit (hit v A B)

theorem find_prime (hv : Num Γ v) (hu : Num Γ u) (ha : Listed Γ A) (hb : Listed Γ B) :
    Num Γ (fun i => fieldPrime (v i) (A i) (B i)) := by
  let m i := candidates (v i) (A i) (B i)
  have r : Num Γ (fun i => max (A i).family.card (B i).family.card) :=
    (ha.count.iteLe hb.count hb.count ha.count).congr fun i => by
      rw [max_def,Support.card,Support.card]
  have a := Num.const Γ 2
  have b := Num.const Γ 1
  have s := ((hv.mul hv).add ((a.mul (r.mul r)).mul (a.mul (hu.add b)))).add (Num.const Γ 3)
  have hm : Num Γ m := (((Num.const Γ 4).mul (s.mul s)).add b).congr fun i => by
    simp only [m,candidates,primeCap,sieve,pow_two]
  exact Machine.first_num (fun i => hit (v i) (A i) (B i)) hm
    (acceptable_bit (A := fun z => A z.1) (B := fun z => B z.1)
      (hv.liftFin m) (hu.liftFin m) (Num.finIndex Γ m) (ha.liftFin m) (hb.liftFin m))

end GIE.Columns
