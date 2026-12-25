module

public import GIReduce.Bound.Ordinary.Enlarge.Ambient

@[expose] public section

/-!
# Returning to the actual pair of source groups

On the original product subgroup the target is saturated for
the joint action. This allows a single paired lift of the answer
after both restorations.
-/

namespace GI.Faithful.Linked.Presented.Side

open GI.Service

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} {x : Presented d m s k n G Q}
    (A B : x.Side)

variable (u : Perm n)

theorem target_sub : A.target B u ⊆ RightSet (listGroup (A.source B)) 1 :=
  fun g hg => (A.source_mem B g).mpr ⟨hg.1,hg.2.1⟩

theorem target_full :
    RightSet (listGroup (A.source B)) 1 ∩ both x ⁻¹' (both x '' A.target B u) =
      A.target B u := by
  ext g
  constructor
  · rintro ⟨hg,t,ht,he⟩
    obtain ⟨ha,hb⟩ := (A.source_mem B g).mp hg
    have ea : image x t.1 = image x g.1 := congrArg Prod.fst he
    have eb : image x t.2 = image x g.2 := congrArg Prod.snd he
    refine ⟨ha,hb,?_,?_⟩
    · exact (congrArg Prod.fst ea).symm.trans (ht.2.2.1.trans (congrArg Prod.fst eb))
    exact (congrArg Prod.snd ea).symm.trans (ht.2.2.2.trans
      (congrArg (fun t => t * u) (congrArg Prod.snd eb)))
  exact fun h => ⟨A.target_sub B u h,g,h,rfl⟩

variable (out : Answer (A.Pairs B))

def visible := out.map (GeneratorCoset.project (A.forget B))

theorem visible_eq : values (A.visible B out) = A.forget B '' values out := by
  cases out with
  | none => exact (Set.image_empty _).symm
  | some z => exact z.project_correct _

def recover : Answer (G × G) :=
  Tables.shrink (ambient x) ((A.original B).pullAnswer 1 (A.visible B out))

theorem recover_exact (h : values out = A.valid B u) :
    values (A.recover B out) = A.target B u := by
  have he := (A.visible_eq B out).trans ((congrArg (Set.image (A.forget B)) h).trans
    (A.image_eq B u))
  have hs : values (A.visible B out) ⊆ both x '' RightSet (listGroup (A.source B)) 1 := by
    rw [he]
    exact Set.image_mono (A.target_sub B u)
  apply (Tables.shrink_exact _ _).trans
  apply ((A.original B).pullAnswer_exact _ _ hs).trans
  change RightSet (listGroup (A.source B)) 1 ∩ both x ⁻¹' values (A.visible B out) = _
  rw [he,A.target_full]

theorem recover_short : Tables.Compact (m+m) (A.recover B out) := Tables.shrink_compact _ _

end GI.Faithful.Linked.Presented.Side
