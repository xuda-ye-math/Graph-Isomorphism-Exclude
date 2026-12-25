module

public import GIMachine.First.Maximal.Program
public import GIMachine.First.Align.Service
public import GIMachine.First.Atom.View

@[expose] public section

/-!
# The maximal quotient routine as a polynomial word formula

The counted generator list and the domain size occupy one temporary
register. Splitting the result produces the class count and the raw
parent fields in domain order.
-/

noncomputable section

namespace GI.RAM.First.Maximal

open Formula Atom

def fee (k t : ℕ) := A k * Least.size t t ^ E

theorem poly_fee (k : ℕ) : Poly (fee k) :=
  (Poly.const _).mul (Align.poly_pow (((Poly.const 16).add Poly.input).add Poly.input) E)

variable {α : Type} {Γ : Context α} (v : α → View) (s : ∀ a, List (v a).G)
    (r : ∀ a, Setoid (Fin (v a).n)) [∀ a, DecidableRel (r a).r]
    (he : ∀ a x y, (x,y) ∈ GI.Blocks.search (RightAction.ofPerm (v a).act)
      (List.finRange (v a).n) (s a) ↔ r a x y)

include he in
theorem word (hn : Num Γ (fun a => (v a).n))
    (hg : Image.PermList Γ (fun a => (s a).map (v a).act)) :
    Word Γ (fun a => Codec.nat.put (Tables.BlockIndex.count (r a)) ++
      (Codec.nat.vector (v a).n).put (parent (r a))) := by
  refine Align.service program fee poly_fee ?_ (hn.put.append hg)
  intro k a t ht u hl hh
  have h := run k (RightAction.ofPerm (v a).act) (s a) (r a) (he a) u hl hh
  rw [RightAction.toPerm_ofPerm] at h
  apply h.mono
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  change (Codec.nat.put (v a).n ++ (Codec.nat.put ((s a).map (v a).act).length ++
    ((s a).map (v a).act).flatMap (Codec.permutation (v a).n).put)).length ≤ t at ht
  rw [List.length_append,List.length_append,Codec.nat_length,Codec.nat_length,List.length_map] at ht
  unfold Least.size
  omega

include he in
theorem parts (hn : Num Γ (fun a => (v a).n))
    (hg : Image.PermList Γ (fun a => (s a).map (v a).act)) :
    Num Γ (fun a => Tables.BlockIndex.count (r a)) ∧
    Word Γ (fun a => fields (List.ofFn (parent (r a)))) := by
  have h := word v s r he hn hg
  refine ⟨h.headField.congr (fun _ => field_zero _ _),?_⟩
  apply (h.afterFields (Num.const _ 2)).congr
  intro a
  rw [Restrict.after_succ]
  exact Restrict.after_one _ _

end GI.RAM.First.Maximal
