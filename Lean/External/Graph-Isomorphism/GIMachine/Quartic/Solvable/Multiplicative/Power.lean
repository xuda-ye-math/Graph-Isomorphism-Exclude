module

public import GIMachine.Quartic.Solvable.Multiplicative.Data
public import GIMachine.First.Atom.Strip.Iterate
public import GIMachine.First.Image.Conditional

@[expose] public section

/-!
# Group powers and ordered products on visible words

An exponent may be a product of many small factors. Each factor acts
on the preceding group element by a bounded power, without ever writing
the full product as a natural number.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative

open Formula Image Atom

variable {α : Type} {Γ : Context α}

def source (v : View) (x : v.G) : Bits := (Codec.permutation v.n).put (v.act x)

theorem source_data (v : α → View) (hn : Num Γ (fun a => (v a).n)) :
    Data Γ (fun a => (v a).G) (fun a => source (v a)) := by
  have b := hn.add (Num.const Γ 1)
  refine ⟨⟨_,b.add (hn.mul b),fun _ _ => Codec.permutation_length_le _⟩,?_,?_,?_⟩
  · apply Word.congr (Scan.Table.identity hn)
    intro a
    rw [source,map_one]
  · intro β Δ e inc x y hx hy
    have h := hn.weaken inc
    apply Word.congr (Scan.Table.mul (p := fun b => (v (e b)).act (x b))
      (r := fun b => (v (e b)).act (y b)) hx hy h)
    intro b
    rw [source,map_mul]
  intro β Δ e inc x y hx hy
  refine (bit_isZero (Scan.Table.distance_num (p := fun b => (v (e b)).act (x b))
    (r := fun b => (v (e b)).act (y b)) hx hy (hn.weaken inc))).congr ?_
  intro b
  rw [Scan.distance_eq,(v (e b)).faithful.eq_iff]

namespace Data

variable {H : α → Type} [∀ a, Group (H a)] {encode : ∀ a, H a → Bits}
    (D : Data Γ H encode)

include D

theorem power (x : ∀ a, H a) {m : α → ℕ} (hx : Word Γ (fun a => encode a (x a)))
    (hm : Num Γ m) : Word Γ (fun a => encode a (x a ^ m a)) := by
  let w := fun a i => encode a (x a ^ (i : ℕ))
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  have hi : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
  obtain ⟨B,hB,hsmall⟩ := D.size
  apply Word.iterate (v := w) _ hm _ hB (fun a _ _ => hsmall a _)
  · exact D.one.congr fun a => by simp only [w,pow_zero]
  have init : Word Δ (fun z => w z.1 z.2) := Word.input Δ none
  apply (D.mul hi (fun z => x z.1 ^ z.2) (fun z => x z.1) init (hx.weaken hi)).congr
  intro z
  rw [show w z.1 (z.2+1) = _ from congrArg (encode z.1) (pow_succ (x z.1) z.2)]

theorem prod (l : ∀ a, List (H a)) (hn : Num Γ (fun a => (l a).length))
    (h : Word (Γ.bindFin (fun a => (l a).length))
      (fun z => encode z.1 ((l z.1).get z.2))) :
    Word Γ (fun a => encode a (l a).prod) := by
  let n := fun a => (l a).length
  let w := fun a i => encode a ((l a).take i).prod
  let Δ := (Γ.bindFin n).adjoin (fun z => w z.1 z.2.val)
  have inc : Inclusion Γ Δ Sigma.fst := ⟨some ∘ some,fun _ _ => rfl⟩
  obtain ⟨B,hB,hsmall⟩ := D.size
  have step : Word Δ (fun z => w z.1 (z.2.val+1)) := by
    have tmp : Word Δ (fun z => w z.1 z.2.val) := Word.input Δ none
    apply (D.mul inc (fun z => ((l z.1).take z.2.val).prod)
      (fun z => (l z.1).get z.2) tmp (h.pull id some (fun _ _ => rfl))).congr
    intro z
    simp only [w,List.take_succ_eq_append_getElem z.2.isLt,List.prod_append,
      List.prod_singleton,List.get_eq_getElem]
  have init : Word Γ (fun a => w a 0) := D.one
  exact (Word.iterateFin (v := w) init hn step hB (fun a _ _ => hsmall a _)).congr
    fun _ => by simp [w]

theorem pow_prod (x : ∀ a, H a) (l : α → List ℕ) (hx : Word Γ (fun a => encode a (x a)))
    (hn : Num Γ (fun a => (l a).length))
    (h : Num (Γ.bindFin (fun a => (l a).length)) (fun z => (l z.1).get z.2)) :
    Word Γ (fun a => encode a (x a ^ (l a).prod)) := by
  let n := fun a => (l a).length
  let w := fun a i => encode a (x a ^ ((l a).take i).prod)
  let Δ := (Γ.bindFin n).adjoin (fun z => w z.1 z.2.val)
  have inc : Inclusion Γ Δ Sigma.fst := ⟨some ∘ some,fun _ _ => rfl⟩
  obtain ⟨B,hB,hsmall⟩ := D.size
  have step : Word Δ (fun z => w z.1 (z.2.val+1)) := by
    have tmp : Word Δ (fun z => w z.1 z.2.val) := Word.input Δ none
    apply ((D.weaken inc).power (fun z => x z.1 ^ ((l z.1).take z.2.val).prod)
      (m := fun z => (l z.1).get z.2) tmp (h.pull id some (fun _ _ => rfl))).congr
    intro z
    simp only [w,List.take_succ_eq_append_getElem z.2.isLt,List.prod_append,
      List.prod_singleton,List.get_eq_getElem,pow_mul]
  have init : Word Γ (fun a => w a 0) := hx.congr fun a => by simp [w]
  exact (Word.iterateFin (v := w) init hn step hB (fun a _ _ => hsmall a _)).congr
    fun _ => by simp [w]

end Data
end GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative
