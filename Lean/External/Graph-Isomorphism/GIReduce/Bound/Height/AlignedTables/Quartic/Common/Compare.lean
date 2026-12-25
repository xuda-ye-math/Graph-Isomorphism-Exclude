module

public import GIReduce.Bound.Height.AlignedTables.Quartic.Common.Top

@[expose] public section

/-!
# A single comparison on the normalized group

The first projection of an equal-top pair, translated by the original
representative, recovers exactly the first assignments agreeing with
some second assignment on the active conjugation actions.
-/

namespace GI.Faithful.Linked.Presented.Common

open Function GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

variable {G Q : Type} [Group G] [Group Q] [Finite Q] [DecidableEq Q] {d m s k n a : ℕ}
    {x : Presented d m s k n G Q} (C : x.Common)
    (T : C.presented.Cuts) (U V : GeneratorCoset C.group)
    (hU : Surjective (C.projection.top.comp (listGroup U.generators).subtype))
    (hV : Surjective (C.projection.top.comp (listGroup V.generators).subtype))

def agreeing : Set C.group :=
  {g | g ∈ U.solutions ∧ ∃ w ∈ V.solutions, T.Agree g w}

noncomputable abbrev board := T.projected _ hU

noncomputable def firstMap : (C.board T U hU).Pairs (C.board T V hV) →* C.group :=
  (listGroup U.generators).subtype.comp ((C.board T U hU).left (C.board T V hV))

theorem agreement (hd : T.Detected) (g : listGroup U.generators) (w : listGroup V.generators) :
    T.Agree (g.val * U.rep) (w.val * C.synchronize U V) ↔
      (C.board T U hU).top g = (C.board T V hV).top w ∧
      (C.board T U hU).action g * T.original U.rep =
        (C.board T V hV).action w * T.original (C.synchronize U V) := by
  rw [T.agree_iff hd]
  change (C.projection.top (g.val * U.rep) =
    C.projection.top (w.val * C.synchronize U V) ∧ _) ↔ _
  rw [map_mul,map_mul,C.synchronize_top U V hV,mul_left_inj,map_mul,map_mul]
  rfl

theorem agreement_image (hd : T.Detected) :
    (fun g => C.firstMap T U V hU hV g * U.rep) ''
      (C.board T U hU).Joined (C.board T V hV)
        (T.original U.rep) (T.original (C.synchronize U V)) = C.agreeing T U V := by
  ext g
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨(mul_mem_rightSet _ _ _).mpr y.val.1.property,
      y.val.2.val * C.synchronize U V,?_,?_⟩
    · rw [C.synchronize_eq U V]
      exact (mul_mem_rightSet _ _ _).mpr y.val.2.property
    exact (C.agreement T U V hU hV hd y.val.1 y.val.2).mpr ⟨y.property,hy⟩
  rintro ⟨hg,w,hw,he⟩
  rw [C.synchronize_eq U V] at hw
  let u : listGroup U.generators := ⟨g * U.rep⁻¹,hg⟩
  let v : listGroup V.generators := ⟨w * (C.synchronize U V)⁻¹,hw⟩
  have hu : u.val * U.rep = g := inv_mul_cancel_right _ _
  have hv : v.val * C.synchronize U V = w := inv_mul_cancel_right _ _
  have hp := (C.agreement T U V hU hV hd u v).mp (by rw [hu,hv]; exact he)
  exact ⟨⟨(u,v),hp.1⟩,hp.2,hu⟩

noncomputable abbrev comparison :=
  (C.board T U hU).paired (C.board T V hV) (C.subgroupNumbering U)
    (C.subgroupNumbering V) C.numbered

variable {j : Internal d} {F : Frame j}
    (data : (C.comparison T U V hU hV).Displayed F a)

noncomputable def compare : Trial F a C.group (s+n) :=
  (C.board T U hU).trial (C.board T V hV) _ _ _ data (T.original U.rep)
    (T.original (C.synchronize U V)) C.host (C.firstMap T U V hU hV) U.rep

theorem compare_exact (hd : T.Detected)
    (hu : (C.board T U hU).Complete) (hv : (C.board T V hV).Complete) :
    (C.compare T U V hU hV data).Exact (C.agreeing T U V) := by
  rw [← C.agreement_image T U V hU hV hd]
  exact (C.board T U hU).trial_exact (C.board T V hV) _ _ _ data _ _
    C.host _ U.rep hu hv (T.onSource.unused U.rep) (T.onSource.unused (C.synchronize U V))

end GI.Faithful.Linked.Presented.Common
