module

public import GIMachine.First.Atom.Probe.Tables
public import GIMachine.First.Align.Service
public import GIMachine.First.Return.Program
public import GIMachine.First.Lift.Solver

@[expose] public section

/-!
# Transferring an ordered list between permutation actions

The input gives two aligned generator lists and the requested elements
in the first action. A single paired lift recovers the second action in
the requested order, retaining all repetitions. The second action only
has to be constant on first-coordinate fibers of the generated subgroup.
-/

noncomputable section

namespace GI.RAM.First.Atom.Lift

open Formula Image
open GI.Faithful (Perm)

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
    {ps ys : (a : α) → Tables.Columns (n a) (m a)}

/-- Zip the two visible projections using their common list index. -/
theorem pack (hn : Num Γ n) (hm : Num Γ m)
    (left : PermList Γ (fun a => (ps a).map Prod.fst))
    (right : PermList Γ (fun a => (ps a).map Prod.snd)) : Scan.Batch Γ ps := by
  have count := Probe.count (l := ps) (f := fun _ => Prod.fst) left
  have l := Probe.entries (l := ps) (f := fun _ => Prod.fst) left hn
  have r := Probe.entries (l := ps) (f := fun _ => Prod.snd) right hm
  exact count.put.append (Restrict.flatMap_word (l := ps)
    (f := fun _ => Request.pairBits) count (Word.append l r))

/-- Run the paired lifting program on a visible list of any length. -/
theorem restore (hn : Num Γ n) (hm : Num Γ m) (hp : Scan.Batch Γ ps)
    (hy : PermList Γ (fun a => (ys a).map Prod.fst))
    (hi : ∀ a, Set.InjOn Prod.fst (listGroup (ps a) : Set (Perm (n a) × Perm (m a))))
    (inside : ∀ a, ∀ y ∈ ys a, y ∈ listGroup (ps a)) :
    Scan.Batch Γ ys := by
  have input : Word Γ (fun a => Request.header (ps a) ++ Return.firsts (ys a)) :=
    (hn.put.append (hm.put.append hp)).append hy
  let L := First.Lift.solver
  refine Align.service (Return.restore L) (fun k t => Return.fee L k * (16+t)^Return.exponent L)
    (fun _ => (Poly.const _).mul (Align.poly_pow ((Poly.const 16).add Poly.input) _)) ?_ input
  intro k a t le u hl hh
  apply (Return.restore_pairs L k (ps a) (ys a) (hi a) (inside a) u hl hh).mono
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp only [Request.header, Return.firsts, Codec.list, List.length_map, List.length_append,
    Codec.nat_length] at le
  unfold First.Lift.volume
  omega

/-- Read every restored second coordinate, without compression. -/
theorem project (hn : Num Γ n) (hm : Num Γ m) (hy : Scan.Batch Γ ys) :
    PermList Γ (fun a => (ys a).map Prod.snd) :=
  Probe.mapTables (l := ys) (fun _ => Prod.snd) hy.count (hy.entries hn hm).right

variable {G : α → Type} [∀ a, Group (G a)]

/-- It suffices for the second action to factor through the first on the
generated subgroup, provided every request belongs to that subgroup. -/
theorem transfer_on (f : ∀ a, G a →* Perm (n a)) (h : ∀ a, G a →* Perm (m a))
    (s t : ∀ a, List (G a))
    (agree : ∀ a, ∀ x ∈ listGroup (s a), ∀ y ∈ listGroup (s a),
      f a x = f a y → h a x = h a y)
    (inside : ∀ a, ∀ x ∈ t a, x ∈ listGroup (s a))
    (hn : Num Γ n) (hm : Num Γ m)
    (hsf : PermList Γ (fun a => (s a).map (f a)))
    (hsh : PermList Γ (fun a => (s a).map (h a)))
    (htf : PermList Γ (fun a => (t a).map (f a))) :
    PermList Γ (fun a => (t a).map (h a)) := by
  let pair := fun a => (f a).prod (h a)
  let gens := fun a => (s a).map (pair a)
  let targets := fun a => (t a).map (pair a)
  have hp : Scan.Batch Γ gens := by
    apply pack hn hm
    · simpa only [gens, pair, List.map_map, Function.comp_def, MonoidHom.prod_apply] using hsf
    · simpa only [gens, pair, List.map_map, Function.comp_def, MonoidHom.prod_apply] using hsh
  have hy : Scan.Batch Γ targets := by
    apply restore hn hm hp
    · simpa only [targets, pair, List.map_map, Function.comp_def, MonoidHom.prod_apply] using htf
    · intro a
      rw [show gens a = (s a).map (pair a) from rfl, listGroup_map]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
      exact Prod.ext he (agree a x hx y hy he)
    · intro a y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      rw [show gens a = (s a).map (pair a) from rfl, listGroup_map]
      exact ⟨x, inside a x hx, rfl⟩
  simpa only [targets, pair, List.map_map, Function.comp_def, MonoidHom.prod_apply]
    using project hn hm hy

/-- A faithful first action and a generating source list suffice for all requests. -/
theorem transfer (f : ∀ a, G a →* Perm (n a)) (h : ∀ a, G a →* Perm (m a))
    (hf : ∀ a, Function.Injective (f a)) (s t : ∀ a, List (G a))
    (hs : ∀ a, listGroup (s a) = ⊤) (hn : Num Γ n) (hm : Num Γ m)
    (hsf : PermList Γ (fun a => (s a).map (f a)))
    (hsh : PermList Γ (fun a => (s a).map (h a)))
    (htf : PermList Γ (fun a => (t a).map (f a))) :
    PermList Γ (fun a => (t a).map (h a)) :=
  transfer_on f h s t (fun a _ _ _ _ e => congrArg (h a) (hf a e))
    (fun a x _ => by rw [hs a]; exact Subgroup.mem_top x) hn hm hsf hsh htf

end GI.RAM.First.Atom.Lift
