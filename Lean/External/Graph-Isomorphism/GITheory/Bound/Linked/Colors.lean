module

public import GITheory.Bound.Linked.Focus

@[expose] public section

/-!
# Restricting one entry to the stabilizer of its source row

The target string absorbs any chosen row transporter. Off the
source fiber both strings are set to false. Thus no row other
than the designated one is tested in this step.
-/

namespace GI.Faithful.Linked.System

variable {G Q I X : Type*} [Group G] [Group Q] (S : System G Q I X)
    (a b : X → Bool) (i : I) [DecidablePred (· ∈ S.fiber i)]

def masked (x : X) := if x ∈ S.fiber i then a x else false

def shifted (z : G) (x : X) := S.masked (fun y => b (S.points.act y z)) i x

def rowMatch (z : G) (g : S.isotropy i) : Prop :=
  ∀ x, S.masked a i x = S.shifted b i z ((S.focused i).act x g)

theorem rowMatch_iff (z : G) (g : S.isotropy i) :
    S.rowMatch a b i z g ↔ S.holds a b i (g.val*z) := by
  constructor
  · intro h x hx
    have he := h x
    rw [S.focused_inside i g hx,masked,ite_eq_left hx,shifted,masked,
      ite_eq_left (S.inside i g hx)] at he
    rw [S.points.act_mul]
    exact he
  · intro h x
    by_cases hx : x ∈ S.fiber i
    · rw [S.focused_inside i g hx,masked,ite_eq_left hx,shifted,masked,
        ite_eq_left (S.inside i g hx),← S.points.act_mul]
      exact h x hx
    rw [S.focused_outside i g hx,masked,ite_eq_right hx,shifted,masked,ite_eq_right hx]

theorem entry_image {j : I} {z : G} (hz : S.labels.act i z = j) :
    S.entry a b i j =
      (fun g : S.isotropy i => g.val*z) '' {g | S.rowMatch a b i z g} := by
  ext u
  constructor
  · rintro ⟨hu,he⟩
    have h : u*z⁻¹ ∈ S.isotropy i := by
      rw [RightAction.mem_stabilizer,S.labels.act_mul,
        show S.labels.act i u = j from hu,← hz,S.labels.act_inv]
    let g : S.isotropy i := ⟨u*z⁻¹,h⟩
    have hm : g.val*z = u := inv_mul_cancel_right _ _
    exact ⟨g,(S.rowMatch_iff a b i z g).mpr (hm.symm ▸ he),hm⟩
  · rintro ⟨g,hg,rfl⟩
    refine ⟨?_,(S.rowMatch_iff a b i z g).mp hg⟩
    change S.labels.act i (g.val*z) = j
    rw [S.labels.act_mul,show S.labels.act i g.val = i from g.property,hz]

end GI.Faithful.Linked.System
