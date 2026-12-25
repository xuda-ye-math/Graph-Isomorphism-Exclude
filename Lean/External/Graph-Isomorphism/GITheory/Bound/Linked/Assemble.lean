module

public import GITheory.Bound.Linked.Kernel

@[expose] public section

/-!
# Assembling one solution from a matching top value

Choose any lift of the top. For each source fiber also lift the
same value inside its successful entry. The difference belongs to
the top kernel. Apply a supported correction to each difference and
multiply the corrections before the original lift.
-/

namespace GI.Faithful.Linked

structure Operations (G Q I : Type*) where
  lift : Q → G
  entry : I → I → Q → G
  adjust : I → G → G

namespace System

variable {G Q I X C : Type*} [Group G] [Group Q] (S : System G Q I X)
    (a b : X → C) (f : Operations G Q I)

structure Correct : Prop where
  lift : ∀ q, S.top (f.lift q) = q
  entry : ∀ i j q, q ∈ S.matrix a b i j →
    f.entry i j q ∈ S.entry a b i j ∧ S.top (f.entry i j q) = q
  adjust : ∀ i g, S.top g = 1 → f.adjust i g ∈ S.supported i ∧
    ∀ x ∈ S.fiber i, S.points.act x (f.adjust i g) = S.points.act x g

def difference (q : Q) (i : I) := f.entry i (S.rows.act i q) q * (f.lift q)⁻¹

def correction (q : Q) (i : I) := f.adjust i (S.difference f q i)

def assemble (l : List I) (q : Q) := (l.map (S.correction f q)).prod * f.lift q

variable {S a b f} (h : S.Correct a b f) (l : List I) {q : Q}
    (hq : q ∈ Matches S.rows (S.matrix a b))

include h hq in
theorem Correct.difference_top (i : I) : S.top (S.difference f q i) = 1 := by
  rw [difference,map_mul,map_inv,(h.entry _ _ _ (hq i)).2,h.lift,mul_inv_cancel]

include h hq in
theorem Correct.support (i : I) : S.correction f q i ∈ S.supported i :=
  (h.adjust _ _ (h.difference_top hq i)).1

include h hq in
theorem Correct.assemble_top : S.top (S.assemble f l q) = q := by
  rw [assemble,map_mul,S.combine_top _ (h.support hq),h.lift,one_mul]

include h hq in
theorem Correct.assemble_holds (hn : l.Nodup) (hc : ∀ i, i ∈ l) :
    S.assemble f l q ∈ S.solutions a b := by
  intro i x hx
  have he : S.points.act x (S.correction f q i) = S.points.act x (S.difference f q i) :=
    (h.adjust _ _ (h.difference_top hq i)).2 _ hx
  rw [assemble,S.points.act_mul,S.combine_inside _ (h.support hq) l hn (hc i) hx,
    he,← S.points.act_mul,difference,inv_mul_cancel_right]
  exact (h.entry i _ _ (hq i)).1.2 _ hx

include h in
theorem Correct.image (hn : l.Nodup) (hc : ∀ i, i ∈ l) :
    S.top '' S.solutions a b = Matches S.rows (S.matrix a b) := by
  ext y
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact S.top_solution _ _ hg
  intro hy
  exact ⟨_,h.assemble_holds l hy hn hc,h.assemble_top l hy⟩

end System
end GI.Faithful.Linked
