module

public import GIMachine.Quartic.Binary.Product
public import GIMachine.Quartic.Binary.Compare
public import GIMachine.First.Atom.Prime.Arithmetic
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Digits

@[expose] public section

/-!
# Reading one coordinate of a product of variable cardinalities

A bound on the full number of rows suffices for every suffix. Compute
the product in binary first. Conversion to unary counts only up to the
supplied bound, even when there are many factors of size one.
-/

namespace GI.RAM.Quartic.Radix

open Formula First.Image GI.Vector.Coordinates.Decompose.Effective

variable {α : Type} {Γ : Context α} {n m : α → ℕ}

private theorem count (n m : ℕ) (h : m ≤ n) :
    (∑ j ∈ Finset.range n, bit (j+1 ≤ m)) = m := by
  have eq (j : ℕ) : bit (j+1 ≤ m) = if j+1 ≤ m then 1 else 0 := by
    split
    · exact bit_true ‹_›
    · exact bit_false ‹_›
  simp_rw [eq]
  rw [← Finset.sum_filter]
  have e : {j ∈ Finset.range n | j+1 ≤ m} = Finset.range m := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [e]
  simp

theorem bounded (hn : Num Γ n) (hm : Word Γ (fun i => Binary.code (m i)))
    (h : ∀ i, m i ≤ n i) : Num Γ m := by
  have t := Binary.le (Binary.ofNum ((Num.index Γ).add (Num.const Γ.bind 1))) hm.lift
  exact (Num.sum' hn t).congr fun i => count _ _ (h i)

theorem mod (hm : Num Γ m) (hn : Num Γ n) : Num Γ (fun i => m i % n i) :=
  (hm.sub (hn.mul (First.Atom.Prime.divide hm hn))).congr
    fun _ => Nat.mod_eq_sub_mul_div.symm

variable {X : α → Type} [∀ i, DecidableEq (X i)]
    (f : ∀ i, X i → ℕ) [∀ i j, NeZero (f i j)] (xs : ∀ i, List (X i))
    {b : α → ℕ} (hb : Num Γ b) (cap : ∀ i, (indices (f i) (xs i)).length ≤ b i)

include hb cap in
theorem size (hn : Num Γ (fun i => (xs i).length))
    (hr : Num (Γ.bindFin (fun i => (xs i).length)) (fun z => f z.1 ((xs z.1).get z.2))) :
    Num Γ (fun i => (indices (f i) (xs i)).length) := by
  refine bounded hb ?_ cap
  apply (Binary.prod (fun i j => f i ((xs i).get j)) hn hr).congr
  intro i
  rw [digits_length,← Fin.prod_ofFn]
  change Binary.code (List.ofFn (f i ∘ (xs i).get)).prod = _
  rw [← List.map_ofFn,List.ofFn_get]

def Entries : Prop :=
  ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
    ∀ j : ∀ z, Fin (xs (e z)).length, Num Δ (fun z => (j z).val) →
      Num Δ (fun z => f (e z) ((xs (e z)).get (j z)))

variable (hr : Entries (Γ := Γ) f xs) (hn : Num Γ (fun i => (xs i).length))

include hb cap hr hn in
theorem suffix {k : α → ℕ} (hk : Num Γ k) :
    Num Γ (fun i => (indices (f i) ((xs i).drop (k i))).length) := by
  let m := fun i => ((xs i).drop (k i)).length
  have hm : Num Γ m := (hn.sub hk).congr fun _ => List.length_drop.symm
  have hp : ∀ i, (indices (f i) ((xs i).drop (k i))).length ≤ b i := by
    intro i
    apply le_trans _ (cap i)
    rw [digits_length,digits_length]
    have e := congrArg (fun l : List (X i) => (l.map (f i)).prod)
      (List.take_append_drop (k i) (xs i))
    simp only [List.map_append,List.prod_append] at e
    rw [← e]
    apply Nat.le_mul_of_pos_left
    rw [← digits_length]
    exact digits_positive _ _
  apply size f _ hb hp hm
  let j : ∀ z : Σ i, Fin (m i), Fin (xs z.1).length :=
    fun z => ⟨k z.1 + z.2.val,by
      have he := z.2.isLt
      simp only [m,List.length_drop] at he
      omega⟩
  have he := hr (Δ := Γ.bindFin m) Sigma.fst ⟨some,fun _ _ => rfl⟩ j
    ((hk.liftFin m).add (Num.finIndex Γ m))
  apply he.congr
  intro z
  simp only [j,List.get_eq_getElem,List.getElem_drop]

include hb cap hr hn in
theorem digit (hd : ∀ i, (xs i).Nodup) {k : ∀ i, Fin (indices (f i) (xs i)).length}
    (hk : Num Γ (fun i => (k i).val)) {j : ∀ i, Fin (xs i).length}
    (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => ((indices (f i) (xs i)).get (k i) ((xs i).get (j i))).val) := by
  have hl := suffix f xs hb cap hr hn (hj.add (Num.const Γ 1))
  have hi := hr (Δ := Γ) id ⟨id,fun _ _ => rfl⟩ j hj
  exact (mod (First.Atom.Prime.divide hk hl) hi).congr fun i =>
    (read_digit _ _ (hd i) (k i) (j i)).symm

end GI.RAM.Quartic.Radix
