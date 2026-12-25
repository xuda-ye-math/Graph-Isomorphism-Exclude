module

public import Isomorphism.First.Quartic.Projection.Order
public import Isomorphism.First.Quartic.Projection.Compute
public import Isomorphism.First.Quartic.Projection.Representatives
public import GIMachine.First.Quartic.LabelScheme.Schreier
public import GITheory.Bound.Small.Both

@[expose] public section

/-!
# Searching a single relative coset domain

A test of two reached cosets uses one membership query in the
opposite subgroup. The traversal and the Schreier list use exactly the
same test. No multiplication table of the ambient group is needed.
-/

namespace GI.RAM.QuarticProjection

open GI.Faithful Formula First First.Image

variable {α : Type} {Γ : Context α} {n : α → ℕ} {G : α → Type}
    [∀ a, Group (G a)] (φ : ∀ a, G a →* Perm (n a))
    (inj : ∀ a, Function.Injective (φ a)) (hn : Num Γ n)
    (x y : ∀ a, GeneratorCoset (G a))
    (hx : Coset Γ (fun a => (x a).project (φ a)))
    (hy : Coset Γ (fun a => (y a).project (φ a)))

include inj hn hy in
theorem coset_matches :
    First.Affine.Chart.Seed.Matches Γ (fun a => Relative.action (Relative.subgroup (y a)))
      (fun a => Relative.origin (Relative.subgroup (y a))) φ := by
  intro β Δ e r he g h hu hv
  apply (subgroup_test (fun b => φ (e b)) (fun b => inj (e b))
    (fun b => (y (e b)).generators) (hn.pull e r he) (Word.pull hy.gens e r he)
    g h hu hv).congr
  intro b
  rw [Relative.same]

private theorem hit_eq {H : Type} [Group H] (a b : GeneratorCoset H)
    [DecidablePred (· ∈ Relative.subgroup b)] :
    (fun u => decide ((Relative.action (Relative.subgroup b)).act
      (Relative.origin (Relative.subgroup b)) u =
      (Relative.action (Relative.subgroup b)).act (Relative.origin (Relative.subgroup b))
        (b.rep * a.rep⁻¹))) = Relative.witness a b := by
  funext u
  apply Bool.eq_iff_iff.mpr
  rw [Relative.witness, decide_eq_true_eq, decide_eq_true_eq, Relative.same,
    mul_inv_rev, inv_inv, mul_assoc]

variable (l : ∀ a, List (G a)) (hl : PermList Γ (fun a => (l a).map (φ a)))
    [∀ a, DecidablePred (· ∈ Relative.subgroup (y a))]

include inj hn hx hy hl in
theorem first_hit :
    PermList Γ (fun a => (((l a).find? (Relative.witness (x a) (y a))).map
      (fun u => u * (x a).rep)).toList.map (φ a)) := by
  let z := fun a => (y a).rep * (x a).rep⁻¹
  have hz : Scan.Table Γ (fun a => φ a (z a)) := by
    simp only [z, map_mul, map_inv]
    exact hy.rep.mul (hx.rep.inv hn) hn
  have h := First.Quartic.LabelScheme.Schreier.hit (ρ := fun a => Relative.action (Relative.subgroup (y a)))
    (x := fun a => Relative.origin (Relative.subgroup (y a))) (f := φ)
    (fun {β} => coset_matches φ inj hn y hy (β := β)) hn l hl z hz
  let w := fun a => (l a).find? (Relative.witness (x a) (y a))
  have rows : PermList Γ (fun a => (w a).toList.map (φ a)) := by
    apply Word.congr h
    intro a
    simp only [z, hit_eq, w]
  let m := fun a => ((w a).toList.map (φ a)).length
  have step := (rows.entries hn).mul (hx.rep.liftFin m) (hn.liftFin m)
  apply Word.congr (rows.map (f := fun a u => u * φ a (x a).rep) step)
  intro a
  dsimp only [w]
  cases (l a).find? (Relative.witness (x a) (y a)) with
  | none => rfl
  | some u =>
    simp only [Option.map_some, Option.toList_some, List.map_cons, List.map_nil, map_mul]

variable [∀ a, DecidableEq (G a)]

include inj hn hx hy hl in
theorem finish_word :
    Word Γ (fun a => (Payload.cosetCodec (n a)).option.put
      ((Relative.shrink (φ a) (Relative.finish (x a) (y a) (l a))).map
        (GeneratorCoset.project (φ a)))) := by
  have w := first_hit φ inj hn x y hx hy l hl
  have raw := First.Quartic.LabelScheme.Schreier.list (ρ := fun a => Relative.action (Relative.subgroup (y a)))
    (x := fun a => Relative.origin (Relative.subgroup (y a))) (f := φ)
    (fun {β} => coset_matches φ inj hn y hy (β := β)) hn l hl (fun a => (x a).generators) hx.gens
  let m := fun a => Sift.schreierList (Relative.action (Relative.subgroup (y a)))
    (Relative.origin (Relative.subgroup (y a))) (x a).generators (l a)
  have gens : PermList Γ (fun a =>
      (compressWith (Relative.member (φ a)) (m a)).map (φ a)) := by
    apply Word.congr (raw.compressed hn)
    intro a
    exact congrArg (Codec.permutation _).list.put
      (Window.compress_map (φ a) (inj a) (Relative.correct (φ a) (inj a)) groupMember_spec (m a))
  apply (Word.iteEq w.count (Num.const _ 0) (Word.bit _ false)
    ((Word.bit _ true).append (Word.append gens w.data))).congr
  intro a
  refine (emit (φ a) (((l a).find? (Relative.witness (x a) (y a))).map
    (fun u => u * (x a).rep)) (compressWith (Relative.member (φ a)) (m a))).trans ?_
  unfold Relative.finish Relative.shrink
  cases (l a).find? (Relative.witness (x a) (y a)) <;> rfl

end GI.RAM.QuarticProjection
