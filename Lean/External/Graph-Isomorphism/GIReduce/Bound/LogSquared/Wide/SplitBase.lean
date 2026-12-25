module

public import GIReduce.Bound.LogSquared.Wide.Gate
public import GIReduce.Bound.Ordinary.Table.Local.Split

@[expose] public section

/-!
# A table base from two jointly faithful projections

Only the first image contributes to the top order. Only the second
degree enters the local allowance. Neither projection has to be
faithful on its own.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Bound GI.Faithful GI.Faithful.Ordinary
variable {d w u N : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

open GI.Tables GI.Faithful.Ordinary.Table.Local
namespace SplitFrame
variable {G : Type} [Group G] {s t n : ℕ} {R : Numbered d s G} (S : Split R)

def tail (w : ℕ) : LocalBase (width d w) where
  degree := S.t
  group := S.localAction.range
  classBound := S.tail.classBound.increase (width_lower d w)
  gens := S.tail.gens
  generated := S.tail.generated

def base (w : ℕ) : Base d (width d w) (MonoidHom.id G) where
  J := { Ordinary.Table.top S.head with
    classBound := (Ordinary.Table.top S.head).classBound.increase (width_lower d w) }
  B := tail S w
  top := (Ordinary.Table.top S.head).classBound
  localBound := S.tail.classBound
  embed := (S.head.equiv.toMonoidHom.comp S.top.rangeRestrict).prod S.localAction.rangeRestrict
  kernel := by
    ext g
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
    change g = 1 ↔ ((Ordinary.Table.cover S.head).project (S.head.equiv (S.top.rangeRestrict g)),
      S.localAction.rangeRestrict g) = (1,1)
    rw [Prod.mk.injEq]
    constructor
    · rintro rfl
      simp only [map_one]
      exact ⟨map_one (Ordinary.Table.cover S.head).project,trivial⟩
    rintro ⟨ht,hl⟩
    have hh : S.head.equiv (S.top.rangeRestrict g) ∈ (Ordinary.Table.cover S.head).project.ker :=
      MonoidHom.mem_ker.mpr ht
    rw [Cover.ker_project] at hh
    have ht' : S.head.equiv (S.top.rangeRestrict g) = 1 := Subgroup.mem_bot.mp hh
    have hx := S.head.equiv.injective (ht'.trans S.head.equiv.map_one.symm)
    apply S.joint
    rw [map_one]
    exact Prod.ext (congrArg Subtype.val hx) (congrArg Subtype.val hl)

theorem index (w : ℕ) :
    (base S w).J.logIndex = Nat.clog 2 (Nat.card S.top.range) := by
  let J := (base S w).J
  have he : J.cyclicLifts = [] := rfl
  have hu : J.subgroup = ⊥ := by
    rw [TopBase.subgroup,he,List.map_nil]
    simp [listGroup]
  change Nat.clog 2 (Nat.card (J.cover.denote ⧸ J.subgroup)) = _
  rw [← Subgroup.index_eq_card,hu,Subgroup.index_bot]
  exact congrArg (Nat.clog 2) (Ordinary.Table.order S.head)

end SplitFrame
end GI.LogSquared.Wide
end
