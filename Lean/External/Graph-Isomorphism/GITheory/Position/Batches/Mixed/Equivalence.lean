module

public import GITheory.Position.Batches.Mixed.Inflate

@[expose] public section

/-!
# The full complement is the ambient group of the smaller layout

Both directions use explicit restriction or extension. This transports
the entire independent action and keeps the projected subgroup as a
separate input to the smaller instance.
-/

namespace GI.Position.Batches.Mixed.Layout

open Equiv

universe v
variable {G X : Type v} {ι : Type*} [Group G] [Fintype X] [DecidableEq X]
  [DecidableEq ι] (A : Layout G X ι) (B : Finset X)

theorem inflate_trim (v : A.complement B) :
    inflate (trim A.action (A.kept B) v) = v.val.val := by
  have hf := (within_iff A.action (A.kept B) v.val).mp v.property
  apply Wreath.ext
  · funext x
    by_cases hx : x ∈ A.kept B
    · exact (inflate_in _ ⟨x,hx⟩).2
    · exact (inflate_out _ hx).2.trans (hf x hx).2.symm
  · ext x
    by_cases hx : x ∈ A.kept B
    · exact (inflate_in _ ⟨x,hx⟩).1
    · exact (inflate_out _ hx).1.trans (hf x hx).1.symm

def embedRetained (g : (A.shrink B).ambient) : A.complement B :=
  ⟨⟨inflate g.val,(A.inflate_iff B _).mpr g.property⟩,
    (within_iff _ _ _).mpr (fun _ hx => inflate_out _ hx)⟩

def retainedEquiv : A.complement B ≃* (A.shrink B).ambient where
  toFun v := ⟨trim A.action (A.kept B) v,
    (A.inflate_iff B _).mp (by rw [A.inflate_trim]; exact v.val.property)⟩
  invFun := A.embedRetained B
  left_inv v := Subtype.ext (Subtype.ext (A.inflate_trim B v))
  right_inv g := Subtype.ext (Wreath.ext
    (funext fun x => (inflate_in g.val x).2)
    (Perm.ext fun x => Subtype.ext (inflate_in g.val x).1))
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

theorem retained_trim (v : A.complement B) :
    (A.retainedEquiv B v).val = trim A.action (A.kept B) v := rfl

theorem retained_extend (g : (A.shrink B).ambient) :
    ((A.retainedEquiv B).symm g).val.val = inflate g.val := rfl

theorem retained_local (g : (A.shrink B).ambient) (hg : (A.shrink B).LocalOnly g) :
    A.LocalOnly ((A.retainedEquiv B).symm g).val := by
  intro x hx
  rw [A.retained_extend]
  by_cases he : x ∈ A.kept B
  · let y : A.kept B := ⟨x,he⟩
    rw [(inflate_in g.val y).1,hg y ((A.shrink_status B y).mpr hx)]
  · exact (inflate_out _ he).1

theorem retained_support (I : Finset (A.kept B)) (g : (A.shrink B).ambient)
    (hg : g ∈ (A.shrink B).batch I) :
    ((A.retainedEquiv B).symm g).val ∈ A.batch (I.map (Function.Embedding.subtype _)) := by
  apply (within_iff _ _ _).mpr
  intro x hx
  change (((A.retainedEquiv B).symm g).val.val).outer x = x ∧
    (((A.retainedEquiv B).symm g).val.val).base x = 1
  rw [A.retained_extend]
  by_cases he : x ∈ A.kept B
  · let y : A.kept B := ⟨x,he⟩
    have hy := (within_iff _ _ _).mp hg y (fun h => hx (Finset.mem_map.mpr ⟨y,h,rfl⟩))
    exact ⟨(inflate_in g.val y).1.trans (congrArg Subtype.val hy.1),
      (inflate_in g.val y).2.trans hy.2⟩
  · exact inflate_out _ he

end GI.Position.Batches.Mixed.Layout
