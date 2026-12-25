module

public import GITheory.Group.Services.Search.Descend

@[expose] public section

/-!
# Restricting faithful domains

Subsets are represented by membership tests and keep their original
point order. Faithfulness on a complement follows when all removed
points were fixed.
-/

namespace GI.Service

variable {G X : Type*} [Group G]

def pick (l : List X) (p : X → Prop) [DecidablePred p] (h : ∃ x ∈ l, p x) :
    {x : X // x ∈ l ∧ p x} := by
  have hf : (l.find? fun x => decide (p x)).isSome := by
    simpa [List.find?_isSome] using h
  have he := (Option.some_get hf).symm
  exact ⟨_,List.mem_of_find?_eq_some he,by simpa using List.find?_some he⟩

namespace Domain

variable (D : Domain G X)

include D in
theorem nontrivial [Nontrivial G] : Nontrivial X := by
  by_contra! h
  obtain ⟨g,hg⟩ := exists_ne (1 : G)
  exact hg (D.ρ.eq_of_act_eq D.faithful fun _ => Subsingleton.elim _ _)

def first [Nonempty X] : X := D.points.head (by
  obtain ⟨x⟩ := ‹Nonempty X›
  intro h
  have := D.covers x
  simp [h] at this)

def other [Nontrivial X] [DecidableEq X] (x : X) : {y : X // x ≠ y} := by
  have he : ∃ y ∈ D.points, x ≠ y := by
    obtain ⟨y,hy⟩ := exists_ne x
    exact ⟨y,D.covers y,hy.symm⟩
  let a := pick D.points (fun y => x ≠ y) he
  exact ⟨a.val,a.property.2⟩

variable (p : X → Prop)

def Stable : Prop := ∀ x, p x → ∀ g, p (D.ρ.act x g)

variable (h : D.Stable p)

def action : RightAction G {x // p x} where
  act x g := ⟨D.ρ.act x g,h x x.property g⟩
  act_one x := Subtype.ext (D.ρ.act_one x)
  act_mul x g u := Subtype.ext (D.ρ.act_mul x g u)

theorem action_faithful (hf : ∀ g, (∀ x, p x → D.ρ.act x g = x) → g = 1) :
    Function.Injective (D.action p h).toPerm := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro g hg
  rw [RightAction.ker_iff_fixed] at hg
  exact Subgroup.mem_bot.mpr (hf g (fun x hx => congrArg Subtype.val (hg ⟨x,hx⟩)))

variable [DecidablePred p]

def slice (hf : ∀ g, (∀ x, p x → D.ρ.act x g = x) → g = 1) : Domain G {x // p x} where
  ρ := D.action p h
  faithful := D.action_faithful p h hf
  points := (D.points.filter fun x => decide (p x)).attachWith p
    (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)
  covers x := (List.mem_attachWith _ x).mpr (List.mem_filter.mpr
    ⟨D.covers _,decide_eq_true x.property⟩)
  nodup := by
    apply List.Nodup.of_map (f := Subtype.val)
    rw [show Subtype.val (p := p) = fun x => id x.val from rfl,
      List.attachWith_map_val,List.map_id]
    exact D.nodup.filter _

def remove (hf : ∀ g x, p x → D.ρ.act x g = x) : Domain G {x // ¬p x} :=
  D.slice (fun x => ¬p x) (by
    intro x hx g hy
    have he := hf g⁻¹ _ hy
    rw [D.ρ.act_inv] at he
    exact hx (he.symm ▸ hy)) (by
    intro g hg
    apply D.ρ.eq_of_act_eq D.faithful
    intro x
    rw [D.ρ.act_one]
    by_cases hx : p x
    · exact hf _ _ hx
    exact hg x hx)

def puncture [DecidableEq X] (x : X) : Domain (D.ρ.stabilizer x) {y // y ≠ x} :=
  (D.restrict (D.ρ.stabilizer x)).remove (fun y => y = x)
    (fun g _ he => he.symm ▸ (show D.ρ.act x g.val = x from g.property))

end Domain
end GI.Service
