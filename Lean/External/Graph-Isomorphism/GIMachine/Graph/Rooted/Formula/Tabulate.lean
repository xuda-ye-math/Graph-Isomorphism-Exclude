module

public import GIMachine.Graph.Rooted.Formula.Arithmetic
public import GIMachine.Graph.Controller.Tabulate
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Polynomially bounded loops for tables and sums

All iterations use the same finite program. The loop index is carried by
the decreasing one-based counter, so prepending yields increasing order.
A dependent interface also permits bodies defined only at valid indices.
-/

namespace GI.RAM.Formula

open GraphControl

variable {α : Type} {Γ : Context α} {m n : α → ℕ}

def Context.bindFin (Γ : Context α) (n : α → ℕ) : Context (Σ x, Fin (n x)) :=
  Γ.bind.reindex (fun z => (z.1, z.2.val))

theorem Num.finIndex (Γ : Context α) (n : α → ℕ) :
    Num (Γ.bindFin n) (fun z => z.2.val) :=
  (Num.index Γ).reindex (fun z : Σ x, Fin (n x) => (z.1, z.2.val))

theorem Word.liftFin {w : α → Bits} (h : Word Γ w) (n : α → ℕ) :
    Word (Γ.bindFin n) (fun z => w z.1) :=
  h.lift.reindex (fun z : Σ x, Fin (n x) => (z.1, z.2.val))

theorem Num.liftFin (h : Num Γ m) (n : α → ℕ) :
    Num (Γ.bindFin n) (fun z => m z.1) := h.ones.liftFin n

theorem Word.tabulateFin (hn : Num Γ n) {f : (x : α) → Fin (n x) → Bits}
    (hf : Word (Γ.bindFin n) (fun z => f z.1 z.2)) :
    Word Γ (fun x => (List.ofFn (f x)).flatten) := by
  apply hn.ones.stage
  intro L
  let M : Layout (Γ.bindFin n) := {
    reg := fun i => match i with | none => L.base | some j => L.reg j
    dst := L.dst
    base := L.base+1
    below := by
      rintro (_ | i)
      · exact Nat.lt_succ_self _
      · exact (L.below i).trans (Nat.lt_succ_self _)
    output := L.output.trans (Nat.lt_succ_self _)
    apart := by
      rintro (_ | i)
      · exact L.output.ne'
      · exact L.apart i }
  obtain ⟨p, b, hb, run⟩ := hf M
  refine ⟨collectWords L.base p, _, (Poly.input.mul (hb.add (Poly.const 3))).add (Poly.const 1), ?_⟩
  intro s x t a le
  rw [ones_length] at le
  have body : Writes s L.base L.dst p (f x) (b t) := by
    intro i tail
    let r := (s.set L.dst tail).set L.base (ones (i.val+1))
    have ready : Ready M r ⟨x,i⟩ t := by
      refine ⟨?_, ?_, ((a.dst tail).next _).free⟩
      · rintro (_ | j)
        · exact State.set_here ..
        · exact ((a.dst tail).next _).read j
      · rintro (_ | j)
        · change (ones (i.val+1)).length ≤ t
          rw [ones_length]
          exact i.isLt.trans_le le
        · exact a.bound j
    have e := run _ _ _ ready
    change RunsTo p r (r.set L.dst (f x i ++ r.reg L.dst)) (b t) at e
    unfold r at e
    rw [State.set_other _ L.output.ne, State.set_here, State.swap_set _ L.output.ne',
      State.set_set] at e
    exact e
  have result := collectWords_run body (a.free _ le_rfl) L.output.ne' (n x) le_rfl (s.reg L.dst)
  rw [State.set_id] at result
  exact result.mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _)

theorem flatMap_range (k : ℕ) (f : ℕ → Bits) :
    (List.ofFn (fun i : Fin k => f i.val)).flatten = (List.range k).flatMap f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append,
      List.range_succ, List.flatMap_append, List.flatMap_singleton]
    simp only [Fin.val_castSucc, List.flatten_cons, List.flatten_nil, List.append_nil,
      Fin.val_last, ih]

theorem Word.tabulate (hn : Num Γ n) {f : α → ℕ → Bits}
    (hf : Word Γ.bind (fun z => f z.1 z.2)) :
    Word Γ (fun x => (List.range (n x)).flatMap (f x)) := by
  have body := hf.reindex (fun z : Σ x, Fin (n x) => (z.1, z.2.val))
  exact (Word.tabulateFin hn (f := fun x i => f x i.val) body).congr
    (fun x => flatMap_range _ (f x))

theorem Word.tabulate' (hn : Num Γ n) {f : α × ℕ → Bits} (hf : Word Γ.bind f) :
    Word Γ (fun x => (List.range (n x)).flatMap (fun i => f (x,i))) :=
  Word.tabulate hn (f := fun x i => f (x,i)) hf

theorem sum_ones (k : ℕ) (f : ℕ → ℕ) :
    (List.range k).flatMap (fun i => ones (f i)) = ones (∑ i ∈ Finset.range k, f i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih,
      Finset.sum_range_succ, ones_add]

theorem Num.sum (hn : Num Γ n) {f : α → ℕ → ℕ} (hf : Num Γ.bind (fun z => f z.1 z.2)) :
    Num Γ (fun x => ∑ i ∈ Finset.range (n x), f x i) :=
  (Word.tabulate hn (f := fun x i => RAM.ones (f x i)) hf.ones).congr
    (fun x => sum_ones _ (f x))

theorem Num.sum' (hn : Num Γ n) {f : α × ℕ → ℕ} (hf : Num Γ.bind f) :
    Num Γ (fun x => ∑ i ∈ Finset.range (n x), f (x,i)) :=
  Num.sum hn (f := fun x i => f (x,i)) hf

theorem Num.sumFin (hn : Num Γ n) {f : (x : α) → Fin (n x) → ℕ}
    (hf : Num (Γ.bindFin n) (fun z => f z.1 z.2)) :
    Num Γ (fun x => ∑ i, f x i) := by
  apply (Word.tabulateFin hn (f := fun x i => RAM.ones (f x i)) hf.ones).congr
  intro x
  change (List.ofFn (RAM.ones ∘ f x)).flatten = RAM.ones (∑ i, f x i)
  rw [← List.map_ofFn, ← Fin.sum_ofFn]
  generalize List.ofFn (f x) = xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons, List.flatten_cons, List.sum_cons, ones_add, ih]

theorem Num.mul (hm : Num Γ m) (hn : Num Γ n) : Num Γ (fun x => m x * n x) := by
  apply (Num.sum hm (f := fun x _ => n x) hn.lift).congr
  intro x
  simp

end GI.RAM.Formula
