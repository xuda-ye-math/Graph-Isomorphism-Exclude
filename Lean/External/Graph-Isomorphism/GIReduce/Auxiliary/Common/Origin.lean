module

public import GIReduce.Auxiliary.Common.Read

@[expose] public section

/-!
# One successful or failed history update

One actual unit over the identity is retained. The supplied coset
representative need not be the image of an identity-labelled pair.
New lifts have the same permutation labels as the input generators.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

namespace Regular

variable {M : Type*} [Ring M] [Algebra F M] (R : Regular F V M)
variable {G : Type*} [Group G] (A : Side F G V)

namespace Supports

variable {R A} (s : R.Supports A)
variable [Finite M] (C : Subalgebra F M) (d : Mˣ) (l : List G)

structure Origin where
  unit : Mˣ
  identity : R.Label A 1 unit
  shift : (unit*d⁻¹).val ∈ C
  lifts : s.Lifts C
  order : lifts.pairs.map Prod.fst = l

inductive Trial
  | proper (missing : R.history C d A ≠ Set.univ)
  | pass (next : s.Origin C d l)

variable {s C d l} {p q : Mˣ}

theorem difference (hp : (p*d⁻¹).val ∈ C) (hq : (q*d⁻¹).val ∈ C) : (p*q⁻¹).val ∈ C := by
  have he := C.mul_mem hp (inverse_mem C (t := q*d⁻¹) hq)
  rwa [← Units.val_mul,mul_inv_rev,inv_inv,← mul_assoc,inv_mul_cancel_right] at he

variable (s) (l) (hl : listGroup l = ⊤) (f : R.Reader A C d)

def accepted (hp : f.get 1 = some p) {t : List (G × Mˣ)} (ht : f.batch l = some t) :
    s.Origin C d l := by
  have hi := f.correct _ _ hp
  have hb := f.batch_some ht
  let xs := t.map fun z => (z.1,z.2*p⁻¹)
  have hx : xs.map Prod.fst = l := by rw [List.map_map]; exact hb.1
  refine ⟨p,hi.1,hi.2,⟨xs,?_,?_⟩,hx⟩
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    have hm := hb.2 v hv
    have he := s.mul hm.1 (s.inv hi.1)
    rw [inv_one,mul_one] at he
    exact ⟨he,difference hm.2 hi.2⟩
  · change listGroup (xs.map Prod.fst) = ⊤
    rw [hx,hl]

def update : s.Trial C d l := by
  match hp : f.get 1 with
  | none =>
    apply Trial.proper
    intro h
    have hh := (f.full 1).mpr (h.symm ▸ Set.mem_univ _)
    simp [hp] at hh
  | some p =>
    match ht : f.batch l with
    | none =>
      apply Trial.proper
      intro h
      have hh := (f.some_iff l).mpr (fun g _ => h.symm ▸ Set.mem_univ g)
      simp [ht] at hh
    | some t => exact .pass (s.accepted l hl f hp ht)

end Supports

end Regular

end GI.Auxiliary.Common
