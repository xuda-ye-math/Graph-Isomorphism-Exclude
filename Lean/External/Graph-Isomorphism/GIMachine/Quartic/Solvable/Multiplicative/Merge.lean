module

public import GIMachine.Quartic.Solvable.Multiplicative.Partial
public import GIMachine.Quartic.Solvable.Multiplicative.Digit
public import GIMachine.First.Atom.Pointwise.Points

@[expose] public section

/-!
# Combining scalar lifts

Step backwards through the primes, storing just a permutation. The
two Euclidean arguments are recovered as lists of small factors from
the position in the list and the current prime.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative

open Formula Atom GI.FiniteAlgebra GI.FiniteAlgebra.Transport

abbrev Combine : Prop :=
  ∀ {α : Type} {Γ : Context α} (v : α → View) (x y : ∀ a, (v a).G) (m n : α → List ℕ),
    Num Γ (fun a => (v a).n) →
    Scan.Table Γ (fun a => (v a).act (x a)) → Scan.Table Γ (fun a => (v a).act (y a)) →
    Word Γ (fun a => Codec.nat.list.put (m a)) → Word Γ (fun a => Codec.nat.list.put (n a)) →
    (∀ a, Commute (x a) (y a)) →
    Scan.Table Γ (fun a => (v a).act (x a ^ Nat.gcdA (m a).prod (n a).prod *
      y a ^ Nat.gcdB (m a).prod (n a).prod))

section

variable {G K : Type} [Group G] [CommGroup K] [DecidableEq K]

def merged (n : ℕ) (s : List G) (f : G →* K) (y : K) (i : ℕ) :=
  let t := imageOrder n (pairs s f)
  let z := imagePair n (pairs s f)
  let rs := smallPrimes n
  (merge t t 1 (liftAt t z y) (rs.drop (rs.length-i))).2

theorem merged_zero (n : ℕ) (s : List G) (f : G →* K) (y : K) :
    merged n s f y 0 = 1 := by simp [merged,merge]

theorem merged_full (n : ℕ) (s : List G) (f : G →* K) (y : K) :
    merged n s f y (smallPrimes n).length =
      scalarLift n (imageOrder n (pairs s f)) (imagePair n (pairs s f)) y := by
  simp only [merged,Nat.sub_self,List.drop_zero,scalarLift]

theorem merged_step (n : ℕ) (s : List G) (f : G →* K) (y : K)
    (ht : imageOrder n (pairs s f) ≠ 0) (i : Fin (smallPrimes n).length) :
    let r := (smallPrimes n).get (reverseIndex i)
    let t := imageOrder n (pairs s f)
    let z := imagePair n (pairs s f)
    let m := ((sizes n s f).take ((reverseIndex i).val+1)).prod
    let k := ((sizes n s f).map fun b => ordCompl[r] b).prod
    merged n s f y (i.val+1) =
      (merged n s f y i.val) ^ Nat.gcdA m k * (liftAt t z y r) ^ Nat.gcdB m k := by
  intro r t z m k
  let l := smallPrimes n
  have hr : r.Prime := (mem_smallPrimes.mp (List.get_mem _ _)).1
  have he : l.length-i.val = (reverseIndex i).val+1 := by
    unfold l
    dsimp only [reverseIndex]
    omega
  have hm : (merge t t 1 (liftAt t z y) (l.drop (l.length-i.val))).1 = m := by
    unfold m sizes
    rw [← List.map_take,he]
    exact remaining n (pairs s f) (liftAt t z y) ht _ _ (List.take_append_drop _ _)
  have hk : complementAt r t = k := by
    unfold k
    rw [complement_product,complementAt,exponentAt_eq hr ht]
    rfl
  have h : l.drop (l.length-(i.val+1)) = r :: l.drop (l.length-i.val) := by
    rw [he]
    exact (List.cons_get_drop_succ (l := l) (n := reverseIndex i)).symm
  change (merge t t 1 (liftAt t z y) (l.drop (l.length-(i.val+1)))).2 = _
  rw [h,merge,combine]
  dsimp only
  rw [hm,hk]
  rfl

end

namespace Inputs

variable {α : Type} {Γ : Context α} {v : α → View} {s : ∀ a, List (v a).G}
    {H : α → Type} [∀ a, CommGroup (H a)] [∀ a, DecidableEq (H a)] [∀ a, Finite (H a)]
    [∀ a, IsCyclic (H a)] {f : ∀ a, (v a).G →* H a} {encode : ∀ a, H a → Bits}
    (I : Inputs Γ v s f encode)

include I

theorem merge_step (C : Combine) (y : ∀ a, H a)
    (hy : Word Γ (fun a => encode a (y a)))
    (ok : ∀ a, y a ^ imageOrder (v a).n (pairs (s a) (f a)) = 1)
    (i : ∀ a, Fin (smallPrimes (v a).n).length) (hi : Num Γ (fun a => (i a).val))
    (hw : Word Γ (fun a => source (v a) (merged (v a).n (s a) (f a) (y a) (i a).val))) :
    Word Γ (fun a => source (v a) (merged (v a).n (s a) (f a) (y a) ((i a).val+1))) := by
  let l := fun a => smallPrimes (v a).n
  let j := fun a => reverseIndex (i a)
  let r := fun a => (l a).get (j a)
  let sizes' := fun a => sizes (v a).n (s a) (f a)
  let t := fun a => imageOrder (v a).n (pairs (s a) (f a))
  let z := fun a => imagePair (v a).n (pairs (s a) (f a))
  let x := fun a => merged (v a).n (s a) (f a) (y a) (i a).val
  let w := fun a => liftAt (t a) (z a) (y a) (r a)
  have list := primes I.degree
  have hj : Num Γ (fun a => (j a).val) := (Restrict.count_num list).sub (hi.add (Num.const Γ 1))
  have hr := Restrict.get_num (i := j) list hj
  have prime (a : α) : (r a).Prime := (mem_smallPrimes.mp (List.get_mem _ _)).1
  have hl := I.local_lift y hy ok hr prime
  have hm := (Pointwise.split_word I.sizes_word (hj.add (Num.const Γ 1))).1
  have hk := complement_word sizes' I.sizes_word hr prime
    (fun a => sizes_pos (v a) (s a) (f a))
  have commute (a : α) : Commute (x a) (w a) :=
    partial_commute (t a) (z a) (y a) ((l a).drop ((l a).length-(i a).val)) (r a)
  have step := C v x w (fun a => (sizes' a).take ((j a).val+1))
    (fun a => (sizes' a).map fun k => ordCompl[r a] k) I.degree hw hl hm hk commute
  refine Word.congr step ?_
  intro a
  exact congrArg (source (v a))
    (merged_step (v a).n (s a) (f a) (y a) (sizes_pos (v a) (s a) (f a)) (i a)).symm

theorem scalar_lift (C : Combine) (y : ∀ a, H a)
    (hy : Word Γ (fun a => encode a (y a)))
    (ok : ∀ a, y a ^ imageOrder (v a).n (pairs (s a) (f a)) = 1) :
    Word Γ (fun a => source (v a) (scalarLift (v a).n (imageOrder (v a).n (pairs (s a) (f a)))
      (imagePair (v a).n (pairs (s a) (f a))) (y a))) := by
  let n := fun a => (smallPrimes (v a).n).length
  let w := fun a i => source (v a) (merged (v a).n (s a) (f a) (y a) i)
  let Δ := (Γ.bindFin n).adjoin (fun z => w z.1 z.2.val)
  have hn : Num Γ n := Restrict.count_num (primes I.degree)
  have D := source_data v I.degree
  obtain ⟨B,hB,sz⟩ := D.size
  have ini : Word Γ (fun a => w a 0) := D.one.congr fun _ => by simp only [w,merged_zero]
  have inc : Inclusion Γ Δ Sigma.fst := ⟨some ∘ some,fun _ _ => rfl⟩
  have step : Word Δ (fun z => w z.1 (z.2.val+1)) :=
    (I.weaken inc).merge_step C (fun z => y z.1) (hy.weaken inc) (fun z => ok z.1)
      Sigma.snd ((Num.finIndex Γ n).pull id some (fun _ _ => rfl)) (Word.input Δ none)
  exact (Word.iterateFin (v := w) ini hn step hB (fun a _ _ => sz a _)).congr
    fun a => congrArg (source (v a)) (merged_full _ _ _ _)

end Inputs
end GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative
