module

public import GIMachine.Quartic.Affine.Height.Enumerate.Selector
public import GIMachine.First.Labels.Transform
public import GIMachine.First.Image.Locate

@[expose] public section

/-!
# Recovering the exposed permutation presentation

The degree and the generator tables form a word of bounded length.
One selector locates its length. A second selector reads each bit at
its original offset. Both use the same kernel and the same exposure.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Height.Enumerate

open Formula Image GI.Height.Compute GI.Vector.Affine.Search

def data (v : Atom.View) (s : List v.G) : Bits :=
  Codec.nat.put v.n ++ (Codec.permutation v.n).list.put (s.map v.act)

def space (n : ℕ) := n + 1 + (n^2 + 1 + n^2 * ((n+1)*(n+1)))

theorem data_bound (v : Atom.View) (s : List v.G) {n : ℕ} (hn : v.n ≤ n)
    (hs : s.length ≤ n^2) : (data v s).length ≤ space n := by
  rw [data,List.length_append,Codec.nat_length]
  apply Nat.add_le_add (Nat.succ_le_succ hn)
  apply le_trans (Atom.Route.packed_bound _ (m := n^2) (by rw [List.length_map]; exact hs))
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _
    (Nat.mul_le_mul (Nat.succ_le_succ hn) (Nat.succ_le_succ hn)))

theorem space_num {α : Type} {Γ : Context α} {n : α → ℕ} (hn : Num Γ n) :
    Num Γ (fun a => space (n a)) := by
  have sq := (hn.mul hn).congr (fun _ => (pow_two _).symm)
  have k := hn.add (Num.const _ 1)
  exact k.add ((sq.add (Num.const _ 1)).add (sq.mul (k.mul k)))

def last : Test := fun v s d => (data v s).length = d
def high : Test := fun v s d => ((data v s).drop d).headD false = true

theorem last_effective : Effective last := by
  intro α Γ v s d hn hg hd
  have hw : Word Γ (fun a => data (v a) (s a)) := hn.put.append hg
  apply (hw.length.iteEq hd (Num.const _ 1) (Num.const _ 0)).congr
  intro a
  unfold last
  split
  · exact (bit_true ‹_›).symm
  exact (bit_false ‹_›).symm

theorem high_effective : Effective high := by
  intro α Γ v s d hn hg hd
  have hw : Word Γ (fun a => data (v a) (s a)) := hn.put.append hg
  apply ((hw.drop hd).iteTop (Num.const _ 1).ones (Num.const _ 0).ones).congr
  intro a
  dsimp only [high]
  split
  · exact congrArg ones (bit_true ‹_›).symm
  exact congrArg ones (bit_false ‹_›).symm

theorem assemble {α : Type} {Γ : Context α} {w : α → Bits} {m : α → ℕ}
    (hm : Num Γ m) (bound : ∀ a, (w a).length < m a)
    (hend : Num (Γ.bindFin m) (fun z => bit ((w z.1).length = z.2.val)))
    (h : Num (Γ.bindFin fun a => (w a).length)
      (fun z => bit (((w z.1).drop z.2.val).headD false = true))) : Word Γ w := by
  have hl : Num Γ (fun a => (w a).length) :=
    firstFin hm (p := fun a i => (w a).length = i.val) hend
      (fun a => ⟨_,bound a⟩) (fun _ => rfl) (fun _ _ h => h.ne')
  have hw : Word (Γ.bindFin fun a => (w a).length) (fun z => [(w z.1).get z.2]) := by
    apply (Word.iteEq h (Num.const _ 1) (Word.bit _ true) (Word.bit _ false)).congr
    intro z
    simp only [bit_eq]
    change (if ((w z.1).drop z.2.val).headD false = true then [true] else [false]) = _
    rw [List.drop_eq_getElem_cons z.2.isLt]
    simp
    cases (w z.1)[z.2.val] <;> rfl
  apply (Restrict.flatMap_word (l := w) (f := fun _ b => [b]) hl hw).congr
  intro a
  change (w a).flatMap (fun b => [b]) = w a
  simp

variable {α : Type} {Γ : Context α}
    (v : α → Atom.View) (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤)
    {T : α → Type} [∀ a, Group (T a)] [∀ a, Nontrivial (T a)]
    (φ : ∀ a, (v a).G →* T a) (hφ : ∀ a, Function.Surjective (φ a))
    (t : ∀ a, List (v a).G) (ht : ∀ a, listGroup (t a) = (φ a).ker)
    (hn : Num Γ (fun a => (v a).n)) (hg : Shown Γ v s) (hu : Shown Γ v t)

set_option maxHeartbeats 500000 in
include hn hg hu in
theorem presentation :
    Word Γ (fun a =>
      let E := model (v a) (s a) (hs a) (φ a) (hφ a) (t a) (ht a)
      data (view E) E.gens) := by
  let E := fun a => model (v a) (s a) (hs a) (φ a) (hφ a) (t a) (ht a)
  let w := fun a => data (view (E a)) (E a).gens
  let m := fun a => space (v a).n + 1
  have hm : Num Γ m := (space_num hn).add (Num.const _ 1)
  have bound : ∀ a, (w a).length < m a := fun a =>
    Nat.lt_succ_of_le (data_bound (view (E a)) (E a).gens ((E a).degree.trans (v a).size.le)
      ((E a).length.trans (Nat.pow_le_pow_left (v a).size.le 2)))
  have chk (k : α → ℕ) (P : Test) (hp : Effective P) :
      Num (Γ.bindFin k) (fun z => bit (P (view (E z.1)) (E z.1).gens z.2.val)) :=
    query (Γ := Γ.bindFin k) (fun z => v z.1) (fun z => s z.1) (fun z => hs z.1)
      (T := fun z => T z.1) (fun z => φ z.1) (fun z => hφ z.1)
      (fun z => t z.1) (fun z => ht z.1) (hn.liftFin k) (hg.liftFin k) (hu.liftFin k)
      P hp _ (Num.finIndex Γ k)
  exact assemble (w := w) hm bound (chk m last last_effective)
    (chk (fun a => (w a).length) high high_effective)

end GI.RAM.First.Quartic.Inflation.Affine.Height.Enumerate
