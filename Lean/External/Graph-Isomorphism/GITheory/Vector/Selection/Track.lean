module

public import GITheory.Vector.Selection.Family

@[expose] public section

/-!
# Remembering an action on the original positions

The current group may be a quotient of a subgroup. An element of the
original group representing it need not be chosen consistently. We keep
the full set of representatives as a subgroup, with a surjective
correspondence in both directions on the retained positions.
-/

namespace GI.Selection

open GI.Tables.Subset

variable {G X L Y N Z : Type} [Group G] [Group L] [Group N] {ρ : RightAction G X}
    {σ : RightAction L Y} {τ : RightAction N Z}

def Agrees (ρ : RightAction G X) (σ : RightAction L Y) (e : Y ↪ X) (g : G) (l : L) : Prop :=
  ∀ y, ρ.act (e y) g = e (σ.act y l)

theorem Agrees.mul {e : Y ↪ X} {g g' : G} {l l' : L}
    (h : Agrees ρ σ e g l) (h' : Agrees ρ σ e g' l') : Agrees ρ σ e (g*g') (l*l') := by
  intro y
  rw [ρ.act_mul,σ.act_mul,h,h']

theorem Agrees.inv {e : Y ↪ X} {g : G} {l : L} (h : Agrees ρ σ e g l) :
    Agrees ρ σ e g⁻¹ l⁻¹ := by
  intro y
  rw [ρ.act_eq_iff,inv_inv,h,σ.inv_act]

structure Track (ρ : RightAction G X) (σ : RightAction L Y) where
  keep : Y ↪ X
  group : Subgroup G
  forward : ∀ g ∈ group, ∃ l, Agrees ρ σ keep g l
  back : ∀ l, ∃ g ∈ group, Agrees ρ σ keep g l

namespace Track

def initial (ρ : RightAction G X) : Track ρ ρ where
  keep := Function.Embedding.refl _
  group := ⊤
  forward g _ := ⟨g,fun _ => rfl⟩
  back g := ⟨g,Subgroup.mem_top _,fun _ => rfl⟩

def fromImage (p : L →* Equiv.Perm X) :
    Track (RightAction.ofPerm p.range.subtype) (RightAction.ofPerm p) where
  keep := Function.Embedding.refl _
  group := ⊤
  forward g _ := by
    obtain ⟨l,h⟩ := g.property
    exact ⟨l,fun x => by change g.val⁻¹ x = (p l)⁻¹ x; rw [h]⟩
  back l := ⟨p.rangeRestrict l,Subgroup.mem_top _,fun _ => rfl⟩

variable (T : Track ρ σ) (U : Subgroup L)

def lift : Subgroup G where
  carrier := {g | g ∈ T.group ∧ ∃ l ∈ U, Agrees ρ σ T.keep g l}
  one_mem' := ⟨T.group.one_mem,1,U.one_mem,fun y => by rw [ρ.act_one,σ.act_one]⟩
  mul_mem' := by
    rintro _ _ ⟨hg,l,hl,he⟩ ⟨hg',l',hl',he'⟩
    exact ⟨T.group.mul_mem hg hg',l*l',U.mul_mem hl hl',he.mul he'⟩
  inv_mem' := by
    rintro _ ⟨hg,l,hl,he⟩
    exact ⟨T.group.inv_mem hg,l⁻¹,U.inv_mem hl,he.inv⟩

theorem lift_le : T.lift U ≤ T.group := fun _ h => h.1

def descend (embed : Z ↪ Y) (a : U →* N) (ha : Function.Surjective a)
    (h : ∀ u : U, Agrees σ τ embed u.val (a u)) : Track ρ τ where
  keep := embed.trans T.keep
  group := T.lift U
  forward := by
    rintro g ⟨_,l,hl,he⟩
    refine ⟨a ⟨l,hl⟩,fun z => ?_⟩
    rw [Function.Embedding.trans_apply,Function.Embedding.trans_apply,he,h ⟨l,hl⟩]
  back := by
    intro n
    obtain ⟨u,rfl⟩ := ha n
    obtain ⟨g,hg,he⟩ := T.back u.val
    exact ⟨g,⟨hg,_,u.property,he⟩,fun z => by
      rw [Function.Embedding.trans_apply,Function.Embedding.trans_apply,he,h u]⟩

def project {S : Type} [Group S] (embed : Z ↪ Y) (i : S →* L) (a : S →* N)
    (ha : Function.Surjective a) (h : ∀ u : S, Agrees σ τ embed (i u) (a u)) : Track ρ τ where
  keep := embed.trans T.keep
  group := T.lift i.range
  forward := by
    rintro g ⟨_,l,⟨s,rfl⟩,he⟩
    exact ⟨a s,fun z => by rw [Function.Embedding.trans_apply,Function.Embedding.trans_apply,he,h s]⟩
  back := by
    intro n
    obtain ⟨u,rfl⟩ := ha n
    obtain ⟨g,hg,he⟩ := T.back (i u)
    exact ⟨g,⟨hg,_,⟨u,rfl⟩,he⟩,fun z => by
      rw [Function.Embedding.trans_apply,Function.Embedding.trans_apply,he,h u]⟩

end Track
end GI.Selection
