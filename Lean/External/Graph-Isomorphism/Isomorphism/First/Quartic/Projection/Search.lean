module

public import Isomorphism.First.Quartic.Projection.Enumerate
public import GIMachine.First.Atom.Pointwise.Select

@[expose] public section

/-!
# Searching the two enumerated lists

For a witness, move each left element into the coordinates of the
right coset, keep the successful entries in order and select the first.
For generators, intersect the unshifted lists and compress the result.
-/

namespace GI.RAM.QuarticProjection

open GI.Faithful Formula First First.Image

variable {α : Type} {Γ : Context α} {n B : α → ℕ} {G : α → Type}
    [∀ a, Group (G a)] [∀ a, DecidableEq (G a)]
    {xs ys : ∀ a, List (G a)} {x y : ∀ a, GeneratorCoset (G a)}
    (φ : ∀ a, G a →* Perm (n a)) (inj : ∀ a, Function.Injective (φ a)) (hn : Num Γ n)

include inj hn in
set_option maxHeartbeats 480000 in
theorem keepMoved (hx : PermList Γ (fun a => (xs a).map (φ a)))
    (hy : PermList Γ (fun a => (ys a).map (φ a))) (f : ∀ a, G a → G a)
    (hf : Scan.Table (Γ.bindFin (fun a => (xs a).length))
      (fun z => φ z.1 (f z.1 ((xs z.1).get z.2)))) :
    PermList Γ (fun a => ((xs a).filter (fun g => decide (f a g ∈ ys a))).map (φ a)) := by
  let m := fun a => (xs a).length
  have h := listed (G := fun z : Σ a, Fin (m a) => G z.1) (n := fun z => n z.1)
    (fun z => φ z.1) (fun z => inj z.1) (hn.liftFin m)
    (xs := fun z => ys z.1) (g := fun z => f z.1 ((xs z.1).get z.2)) (hy.liftFin m) hf
  have v := ShortRead.mapped (l := xs) (f := fun a => φ a) hn hx
  apply Word.congr (Atom.Pointwise.select (l := xs) (fun a g => decide (f a g ∈ ys a))
    (fun a g => (Codec.permutation (n a)).put (φ a g)) (length_map hx) ?_ v)
  · intro a
    simp only [Codec.list, List.length_map, List.flatMap_map]
  apply h.congr
  intro z
  split
  · exact bit_true (of_decide_eq_true ‹_›)
  · exact bit_false (fun e => ‹¬_› (decide_eq_true e))

variable {s t : ∀ a, List (G a)} [∀ a, Finite (G a)]

include inj hn in
theorem common (hc : ∀ a, Nat.card (G a) ≤ B a)
    (hx : PermList Γ (fun a => (Enumeration.words (s a) (B a)).map (φ a)))
    (hy : PermList Γ (fun a => (Enumeration.words (t a) (B a)).map (φ a))) :
    PermList Γ (fun a => (compressWith (Enumeration.member (B a))
      (Enumeration.common (B a) (s a) (t a))).map (φ a)) := by
  let l := fun a => Enumeration.words (s a) (B a)
  have rows := ShortRead.mapped (l := l) (f := fun a => φ a) hn hx
  have e := keepMoved φ inj hn (xs := l) (ys := fun a => Enumeration.words (t a) (B a))
    hx hy (fun _ g => g) rows
  apply Word.congr (e.compressed hn)
  intro a
  exact congrArg (Codec.permutation _).list.put
    (Window.compress_map (φ a) (inj a) (Enumeration.member_spec (hc a)) groupMember_spec
      (Enumeration.common (B a) (s a) (t a)))

include inj hn in
omit [∀ a, Finite (G a)] in
theorem witness (hx : PermList Γ (fun a => (Enumeration.words (x a).generators (B a)).map (φ a)))
    (hy : PermList Γ (fun a => (Enumeration.words (y a).generators (B a)).map (φ a)))
    (hu : Scan.Table Γ (fun a => φ a (x a).rep)) (hv : Scan.Table Γ (fun a => φ a (y a).rep)) :
    PermList Γ (fun a => (Enumeration.witness (B a) (x a) (y a)).toList.map (φ a)) := by
  let l := fun a => Enumeration.words (x a).generators (B a)
  let m := fun a => (l a).length
  have h := ShortRead.mapped (l := l) (f := fun a => φ a) hn hx
  have k := hn.liftFin m
  have e := (h.mul (hu.liftFin m) k).mul ((hv.inv hn).liftFin m) k
  let f := fun a (g : G a) => g * (x a).rep * (y a).rep⁻¹
  have good := keepMoved φ inj hn hx hy f (by simp only [f, map_inv, map_mul]; exact e)
  let pass := fun a => (l a).filter (fun g =>
    decide (f a g ∈ Enumeration.words (y a).generators (B a)))
  let first := fun a => ((pass a).map (φ a)).head?.toList
  let c := fun a => (first a).length
  have one : PermList Γ first := Atom.Probe.first good hn
  have row := (one.entries hn).mul (hu.liftFin c) (hn.liftFin c)
  apply Word.congr (one.map (f := fun a g => g * φ a (x a).rep) row)
  intro a
  simp only [first, pass, l, f, List.head?_map, List.head?_filter, Enumeration.witness]
  generalize List.find? _ _ = z
  cases z with
  | none => rfl
  | some w => simp only [Option.map_some, Option.toList_some, List.map_cons,
      List.map_nil, map_mul]

end GI.RAM.QuarticProjection
