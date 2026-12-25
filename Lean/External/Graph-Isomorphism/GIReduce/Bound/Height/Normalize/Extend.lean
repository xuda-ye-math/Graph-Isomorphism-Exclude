module

public import GIReduce.Bound.Height.Normalize.Translate

@[expose] public section

/-!
# Computing an independent envelope by the common enlarged action

The full common hull supplies every independently chosen row at
one remaining top. Multiplication by the original representative
and the inclusions in both covers are the only translation steps.
-/

namespace GI.Faithful.Linked.Presented.Side

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (A B : x.Side)

variable (C : x.Common) (ha : C.Inside A) (hb : C.Inside B)
    (z : GeneratorCoset (A.Product B)) (u : Perm n)

def extended (v : C.projection.hull) := C.joined ha hb v * z.rep

variable (hz : z.rep ∈ A.equality B u)

include hz in
theorem extended_mem (v : C.projection.hull) :
    A.extended B C ha hb z v ∈ A.envelope B u (Set.range (A.place B C ha hb z)) := by
  refine ⟨A.equal_products B u _ _ hz (C.joined_equal ha hb v),?_,?_⟩
  · obtain ⟨g,hg⟩ := C.projection.onto (C.projection.read v)
    refine ⟨A.place B C ha hb z g,⟨g,rfl⟩,?_⟩
    apply (A.translated_top B z (A.joinMap B C ha hb g) (C.joined ha hb v)).mpr
    exact congrArg Subtype.val hg
  intro i
  obtain ⟨g,hg,he⟩ := C.projection.replay v (x.P.rows (B.projection.read z.rep.2) i)
  refine ⟨A.place B C ha hb z g,⟨g,rfl⟩,?_,?_⟩
  · apply (A.translated_top B z (A.joinMap B C ha hb g) (C.joined ha hb v)).mpr
    exact congrArg Subtype.val hg
  exact (A.translated_row B z (A.joinMap B C ha hb g) (C.joined ha hb v) i).mpr he

private theorem joint_value (p : A.Product B) (g : C.group)
    (hg : B.projection.read (A.joinMap B C ha hb g).2 = B.projection.read p.2)
    (he : ∀ i, A.possibleRow B (Set.range (A.place B C ha hb z)) (p*z.rep) i) :
    (C.projection.top g,B.projection.value p.2) ∈ C.projection.hull := by
  intro i
  obtain ⟨j,rfl⟩ := (x.P.rows (B.projection.read z.rep.2)).surjective i
  obtain ⟨_,⟨r,rfl⟩,ht,hr⟩ := he j
  have h := (A.translated_top B z (A.joinMap B C ha hb r) p).mp ht
  refine ⟨r,Subtype.ext (h.trans hg.symm),?_⟩
  exact (A.translated_row B z (A.joinMap B C ha hb r) p j).mp hr

include hz in
theorem extended_eq :
    Set.range (A.extended B C ha hb z) =
      A.envelope B u (Set.range (A.place B C ha hb z)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v,rfl⟩
    exact A.extended_mem B C ha hb z u hz v
  rintro p ⟨hp,⟨_,⟨g,rfl⟩,hg⟩,hr⟩
  let q := p*z.rep⁻¹
  have hq : q*z.rep = p := inv_mul_cancel_right _ _
  have ht : B.projection.read (A.joinMap B C ha hb g).2 = B.projection.read q.2 := by
    rw [← A.translated_top B z,hq]
    exact hg
  let v : C.projection.hull := ⟨(C.projection.top g,B.projection.value q.2),
    A.joint_value B C ha hb z q g ht (by rw [hq]; exact hr)⟩
  have hv := (C.joined_iff ha hb v q (A.equal_difference B z u hp hz)).mpr
    (Prod.ext ht rfl)
  exact ⟨v,(congrArg (fun a => a*z.rep) hv).trans hq⟩

end GI.Faithful.Linked.Presented.Side
