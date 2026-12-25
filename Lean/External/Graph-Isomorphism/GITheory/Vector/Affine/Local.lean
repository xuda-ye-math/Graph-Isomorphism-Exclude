module

public import GITheory.Vector.Affine.Window

@[expose] public section

/-!
# The affine action on a single component quotient
-/

namespace GI.Vector.Affine.System

open GI.FiniteAlgebra Subgroup

variable {F G V I : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {f : G → V} {M : Subgroup G} (S : System ρ f M I) (i : I)

abbrev Component := V ⧸ S.window i

def localLinear : LinearRight F (S.localGroup i) (S.Component i) where
  act g := (S.window i).mapQ (S.window i) (ρ.act g.val) (fun _ hv => S.stable i _ g.property _ hv)
  act_one x := by
    obtain ⟨v,rfl⟩ := (S.window i).mkQ_surjective x
    exact congrArg (S.window i).mkQ (ρ.act_one v)
  act_mul g h x := by
    obtain ⟨v,rfl⟩ := (S.window i).mkQ_surjective x
    exact congrArg (S.window i).mkQ (ρ.act_mul g.val h.val v)

theorem local_apply (g : S.localGroup i) (v : V) :
    (S.localLinear i).act g ((S.window i).mkQ v) = (S.window i).mkQ (ρ.act g.val v) := rfl

def localOffset (g : S.localGroup i) : S.Component i := (S.window i).mkQ (f g.val)

theorem local_cocycle (hc : ρ.Cocycle f) : (S.localLinear i).Cocycle (S.localOffset i) :=
  fun g h => (congrArg (S.window i).mkQ (hc g.val h.val)).trans (map_add _ _ _)

abbrev part := (S.A i).subgroupOf (S.localGroup i)

theorem local_commutes {C : Subgroup (S.localGroup i)}
    (h : CommuteOn ρ f (S.A i) (C.map (S.localGroup i).subtype)) :
    CommuteOn (S.localLinear i) (S.localOffset i) (S.part i) C := by
  intro a ha b hb
  have e := h a.val ha b.val (mem_map_of_mem _ hb)
  refine ⟨?_,congrArg (S.window i).mkQ e.2⟩
  intro v
  obtain ⟨u,rfl⟩ := (S.window i).mkQ_surjective v
  exact congrArg (S.window i).mkQ (e.1 u)

variable [Finite V] [Finite I] [Finite G] [M.Normal] (hs : ρ.Simple)
    (hc : ρ.Cocycle f) (hm : NoFixed ρ M) (hn : ¬ Principal ρ f)

include hs hc hm hn

theorem local_simple : (S.localLinear i).Simple := by
  intro T ht
  have hu : StableOn ρ (S.localGroup i) (T.comap (S.window i).mkQ) :=
    fun g hg v hv => ht ⟨g,hg⟩ ⟨(S.window i).mkQ v,hv,rfl⟩
  have hl : S.window i ≤ T.comap (S.window i).mkQ :=
    fun _ hv => Submodule.mem_comap.mpr (by rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero _).mpr hv]; exact T.zero_mem)
  have hi := Submodule.comap_injective_of_surjective (S.window i).mkQ_surjective
  exact (S.window_maximal hs hc hm hn i _ hu hl).imp
    (fun he => hi (by rw [he,Submodule.comap_bot,Submodule.ker_mkQ]))
    (fun he => hi (by rw [he,Submodule.comap_top]))

theorem part_full : (S.part i).map (S.localGroup i).subtype = S.A i :=
  map_subgroupOf_eq_of_le ((S.inside i).trans (S.in_local hs hc hm hn i))

theorem local_noFixed : NoFixed (S.localLinear i) (S.part i) := by
  intro v hv
  obtain ⟨w,rfl⟩ := (S.window i).mkQ_surjective v
  obtain ⟨t,ht,u,hu,rfl⟩ := Submodule.mem_sup.mp
    ((S.window_sup hs hc hm hn i).ge (show w ∈ (⊤ : Submodule F V) from Submodule.mem_top))
  have hz : (S.window i).mkQ u = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hu
  rw [map_add,hz,add_zero] at hv ⊢
  refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  intro g hg
  have hle := S.inside i hg
  have h₁ : ρ.act g t - t ∈ S.window i :=
    (Submodule.Quotient.eq _).mp (hv ⟨g,S.in_local hs hc hm hn i hle⟩ hg)
  have h₂ : ρ.act g t ∈ S.piece i := fixed_stable (S.rest_normal i) g hle t ht
  exact sub_eq_zero.mp (S.joint hm ((S.piece i).sub_mem h₂ ht) h₁)

end GI.Vector.Affine.System
