module

public import GIReduce.Bound.LogSquared.Wide.Correlation
public import GIReduce.Bound.Ordinary.Enlarge.Ambient

@[expose] public section

/-!
# Recovering the original elements of one side of an intersection

Sift on two faithful domains. A lift need not be unique. The kernel
of the restricted second projection must be included in the answer.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide.Change
open GI.Faithful
variable {G Y Z L : Type} [Group G] [Group Y] [Group Z] [Group L]
    (θ : G →* Y) (π : Y →* Z) (ks : List Y) (hk : listGroup ks = π.ker)
    (a b : GeneratorCoset G)

open GI.Faithful.Linked.Presented.Side (productAction productAction_injective)

variable {m n : ℕ} (u : G →* Perm m) (v : Y →* Perm n)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (z : Option (GeneratorCoset Y))

def back :=
  let x := paired θ ks a
  let r := Lifts.compute (productAction u v) v (productAction_injective _ _ hu hv)
    hv (MonoidHom.snd G Y) x.generators
  (r.pullAnswer x.rep z).map (GeneratorCoset.project (MonoidHom.fst G Y))

include hk in
theorem back_exact
    (hz : (GeneratorCoset.interpret z).solutions =
      (send θ ks a).solutions ∩ (send θ ks b).solutions) :
    (GeneratorCoset.interpret (back θ ks a u v hu hv z)).solutions =
      a.solutions ∩ (π.comp θ) ⁻¹' ((π.comp θ) '' b.solutions) := by
  let x := paired θ ks a
  let r := Lifts.compute (productAction u v) v (productAction_injective _ _ hu hv)
    hv (MonoidHom.snd G Y) x.generators
  have hs : (GeneratorCoset.interpret z).solutions ⊆ (MonoidHom.snd G Y) '' x.solutions := by
    rw [hz,second θ π ks hk a]
    exact Set.inter_subset_left
  rw [back,projected_solutions,r.pullAnswer_exact _ _ hs,hz,← second θ π ks hk a]
  change MonoidHom.fst G Y '' (x.solutions ∩ MonoidHom.snd G Y ⁻¹'
    (MonoidHom.snd G Y '' x.solutions ∩ (send θ ks b).solutions)) = _
  rw [send,close_set π _ hk,GeneratorCoset.project_correct,Set.image_image]
  ext g
  constructor
  · rintro ⟨p,⟨hp,_,t,ht,he⟩,rfl⟩
    obtain ⟨hg,eq⟩ := (paired_set θ π ks hk a _).mp hp
    exact ⟨hg,t,ht,he.trans eq⟩
  rintro ⟨hg,t,ht,he⟩
  have hp : (g,θ g) ∈ x.solutions := (paired_set θ π ks hk a _).mpr ⟨hg,rfl⟩
  exact ⟨(g,θ g),⟨hp,⟨_,hp,rfl⟩,t,ht,he⟩,rfl⟩

end GI.LogSquared.Wide.Change
