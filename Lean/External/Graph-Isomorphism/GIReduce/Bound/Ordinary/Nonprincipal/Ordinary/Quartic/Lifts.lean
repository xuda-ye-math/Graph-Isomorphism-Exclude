module

public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Quartic.Denominator

@[expose] public section

/-!
# Ordinary projections given by direct clipping

Clipping need not be multiplicative in the cover. Its values become
homomorphisms after applying the projection onto the child quotient.
The top slot is assigned the identity even if it contains points.
-/

namespace GI.Abelian.Preliminary.Cover.Chart.Cut

open GI.Service GI.Faithful Subgroup

variable {H G Q I : Type} [Group H] [Group G] [Group Q] {n : ℕ} {C : Chart H Q I n}
    {K : I → Type} [∀ i, Group (K i)] {q : H →* G} {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} {N : List H} (h : C.Cut q π e N)

variable [DecidableEq I]

def put (i : I) (x : C.top.ker) : C.top.ker :=
  ⟨C.clip (Direct.singleton i) x.val,by
    rw [MonoidHom.mem_ker,DFunLike.congr_fun h.top _,MonoidHom.comp_apply,
      Direct.clip_eq q π e C.top h.top C.clip h.clip Direct.singleton i x]
    exact (Direct.mask π e Direct.singleton i (Direct.toKernel q π C.top h.top x)).property⟩

theorem entry_put (i j : I) (x : C.top.ker) :
    h.toValid.entry j (h.put i x) =
      if j = i then h.toValid.entry j x else 1 := by
  have hh : Direct.toKernel q π C.top h.top (h.put i x) =
      Direct.mask π e Direct.singleton i (Direct.toKernel q π C.top h.top x) :=
    Subtype.ext (Direct.clip_eq q π e C.top h.top C.clip h.clip Direct.singleton i x)
  change e (Direct.toKernel q π C.top h.top (h.put i x)) j = _
  simp only [hh,Direct.mask_apply,Direct.singleton,decide_eq_true_eq]
  rfl

def lift : Option I → C.top.ker → C.top.ker
  | none => fun _ => 1
  | some i => h.put i

variable {P : Type} [Group P] (f : H →* P) (hf : f.ker = listGroup N)

def row (i : I) : C.top.ker →* P where
  toFun x := f (h.put i x).val
  map_one' := by
    rw [← map_one f]
    apply h.follows f hf
    change q (C.clip (Direct.singleton i) (1 : C.top.ker).val) = _
    rw [h.toValid.clip_entry,map_one,map_one,map_one]
  map_mul' x y := by
    rw [← map_mul f]
    apply h.follows f hf
    simp only [put,h.toValid.clip_entry,map_mul]

def factor : Option I → C.top.ker →* P
  | none => 1
  | some i => h.row f hf i

theorem factor_lift (a : Option I) (x : C.top.ker) :
    f (h.lift a x).val = h.factor f hf a x := by
  cases a with
  | none => exact map_one f
  | some => rfl

theorem row_same (i : I) (x : C.top.ker) :
    h.row f hf i (h.put i x) = h.row f hf i x := by
  apply h.follows f hf
  change q (C.clip (Direct.singleton i) (h.put i x).val) =
    q (C.clip (Direct.singleton i) x.val)
  rw [h.toValid.clip_entry,h.toValid.clip_entry,h.entry_put,ite_eq_left rfl]

theorem same (a : Option I) (x : C.top.ker) :
    h.factor f hf a (h.lift a x) = h.factor f hf a x := by
  cases a with
  | none => rfl
  | some i => exact h.row_same f hf i x

theorem different (a b : Option I) (hne : a ≠ b) (x : C.top.ker) :
    h.factor f hf b (h.lift a x) = 1 := by
  cases b with
  | none => rfl
  | some j =>
    cases a with
    | none => exact map_one (h.row f hf j)
    | some i =>
      rw [← map_one f]
      apply h.follows f hf
      change q (C.clip (Direct.singleton j) (h.put i x).val) = q 1
      rw [h.toValid.clip_entry,h.entry_put,
        ite_eq_right (fun he => hne (congrArg some he.symm)),map_one,map_one]

theorem separate (x : C.top.ker) :
    (∀ a, h.factor f hf a x = 1) ↔ f x.val = 1 := by
  obtain ⟨E,he⟩ := h.rows
  rw [h.zero_iff f hf he]
  constructor
  · exact fun hx i => (h.row_zero_iff f hf he i x).mp (hx (some i))
  rintro ht (_|i)
  · rfl
  exact (h.row_zero_iff f hf he i x).mpr (ht i)

end GI.Abelian.Preliminary.Cover.Chart.Cut
