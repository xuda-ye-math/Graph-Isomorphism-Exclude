module

public import GITheory.Group.Services.Search.Small
public import GITheory.Group.Maps.Compute

@[expose] public section

/-!
# Certification and recovery of an isomorphism from paired generators

Two order computations suffice when the target pair generates its
group and the group orders agree. On success the two orientations of
paired sifting compute the forward and inverse maps.
-/

namespace GI.Abelian.Realize.PairTest

open GI.Service GI.Sift

variable {G H X Y : Type} [Group G] [Group H] (D : Domain G X) (E : Domain H Y)
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def order (p : List (G × H)) :=
  let base := E.points.map Sum.inr ++ D.points.map Sum.inl
  let action := Paired.action D.ρ E.ρ
  Sift.order (tentative action base (strongList action base p))

theorem order_eq (p : List (G × H)) : order D E p = Nat.card (listGroup p) :=
  (strongList_correct (Paired.action D.ρ E.ρ)
    (Paired.base D.ρ E.ρ D.points E.points D.covers E.covers
      D.faithful E.faithful (listGroup p))).2.2.order_eq

theorem strong_length (p : List (G × H)) :
    (strongList (Paired.action D.ρ E.ρ) (E.points.map Sum.inr ++ D.points.map Sum.inl) p).length
      ≤ p.length + (Fintype.card Y + Fintype.card X) * (Fintype.card X + Fintype.card Y) := by
  simpa only [List.length_append,List.length_map,D.length,E.length,Fintype.card_sum] using
    (strongList_correct (Paired.action D.ρ E.ρ)
      (Paired.base D.ρ E.ρ D.points E.points D.covers E.covers
        D.faithful E.faithful (listGroup p))).2.1

def test (n : ℕ) (a b : H) (x y : G) :=
  decide (D.order [x,y] = n ∧ order D E [(x,a),(y,b)] = n)

variable {D E} {n : ℕ} {a b : H} {x y : G} {p : List (G × H)}

def Graph (p : List (G × H)) :=
  ∃ e : G ≃* H, listGroup p = equalPairs e.toMonoidHom (MonoidHom.id H)

theorem graph_of_card [Finite G] [Finite H] (hg : Nat.card G = n) (hh : Nat.card H = n)
    (hx : (listGroup p).map (MonoidHom.fst _ _) = ⊤)
    (hy : (listGroup p).map (MonoidHom.snd _ _) = ⊤)
    (hp : Nat.card (listGroup p) = n) : Graph p := by
  let K := listGroup p
  let f := (MonoidHom.fst G H).comp K.subtype
  let g := (MonoidHom.snd G H).comp K.subtype
  have hf : Function.Bijective f := by
    refine (Nat.bijective_iff_surjective_and_card f).mpr ⟨?_,hp.trans hg.symm⟩
    intro u
    obtain ⟨w,hw,he⟩ := hx.ge (Subgroup.mem_top u)
    exact ⟨⟨w,hw⟩,he⟩
  have hh' : Function.Bijective g := by
    refine (Nat.bijective_iff_surjective_and_card g).mpr ⟨?_,hp.trans hh.symm⟩
    intro u
    obtain ⟨w,hw,he⟩ := hy.ge (Subgroup.mem_top u)
    exact ⟨⟨w,hw⟩,he⟩
  let F := MulEquiv.ofBijective f hf
  let U := MulEquiv.ofBijective g hh'
  let e := F.symm.trans U
  have he (z : K) : e z.val.1 = z.val.2 :=
    congrArg U (F.symm_apply_apply z)
  refine ⟨e,?_⟩
  ext z
  constructor
  · exact fun hz => he ⟨z,hz⟩
  intro hz
  obtain ⟨w,hw⟩ := hf.2 z.1
  have h₁ : w.val.1 = z.1 := hw
  have h₂ : w.val.2 = z.2 := (he w).symm.trans ((congrArg e h₁).trans hz)
  exact (Prod.ext h₁ h₂ : w.val = z) ▸ w.property

theorem sound [Finite G] [Finite H] (hg : Nat.card G = n) (hh : Nat.card H = n)
    (ha : listGroup [a,b] = ⊤) (ht : test D E n a b x y) :
    Graph [(x,a),(y,b)] := by
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true ht
  rw [Domain.order_eq] at h₁
  rw [order_eq] at h₂
  refine graph_of_card hg hh ?_ ?_ h₂
  · rw [← listGroup_map]
    exact (listGroup [x,y]).eq_top_of_le_card (by rw [hg,h₁])
  rw [← listGroup_map]
  exact ha

theorem accepts (e : G ≃* H) (hh : Nat.card H = n) (ha : listGroup [a,b] = ⊤)
    (hx : e x = a) (hy : e y = b) : test D E n a b x y := by
  let c := e.symm.toMonoidHom.prod (MonoidHom.id H)
  have hcg : Function.Injective c := fun _ _ he => congrArg Prod.snd he
  have he : [a,b].map c = [(x,a),(y,b)] := by
    rw [← hx,← hy]
    simp [c]
  have hf : [a,b].map e.symm.toMonoidHom = [x,y] := by rw [← hx,← hy]; simp
  apply decide_eq_true
  rw [Domain.order_eq,order_eq,← he,← hf,listGroup_map,listGroup_map,ha,
    Subgroup.map_top_of_surjective _ e.symm.surjective,Subgroup.card_top,
    Subgroup.map_top,← Nat.card_congr (MonoidHom.ofInjective hcg).toEquiv,
    Nat.card_congr e.toEquiv,hh]
  exact ⟨rfl,rfl⟩

theorem reverse {e : G ≃* H} (he : listGroup p = equalPairs e.toMonoidHom (MonoidHom.id H)) :
    listGroup (p.map Prod.swap) = equalPairs e.symm.toMonoidHom (MonoidHom.id G) := by
  change listGroup (p.map MulEquiv.prodComm.toMonoidHom) = _
  rw [listGroup_map,he]
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact e.symm_apply_eq.mpr (show w.2 = e w.1 from Eq.symm hw)
  intro hz
  exact ⟨z.swap,e.eq_symm_apply.mp (show z.2 = e.symm z.1 from Eq.symm hz),rfl⟩

variable (D E) (p)

def forward := Paired.lift E.ρ D.ρ E.points D.points (p.map Prod.swap)

def backward := Paired.lift D.ρ E.ρ D.points E.points p

theorem computed {e : G ≃* H} (he : listGroup p = equalPairs e.toMonoidHom (MonoidHom.id H)) :
    forward D E p = e ∧ backward D E p = e.symm := by
  constructor
  · funext t
    exact e.symm_apply_eq.mp (Paired.lift_correct E.ρ D.ρ E.points D.points E.covers D.covers
      E.faithful D.faithful _ (reverse he) t (e.symm.surjective t))
  funext t
  exact e.eq_symm_apply.mpr (Paired.lift_correct D.ρ E.ρ D.points E.points
    D.covers E.covers D.faithful E.faithful _ he t (e.surjective t))

def recover (h : Graph p) : G ≃* H where
  toFun := forward D E p
  invFun := backward D E p
  left_inv := by
    obtain ⟨e,he⟩ := h
    rw [(computed D E p he).1,(computed D E p he).2]
    exact e.symm_apply_apply
  right_inv := by
    obtain ⟨e,he⟩ := h
    rw [(computed D E p he).1,(computed D E p he).2]
    exact e.apply_symm_apply
  map_mul' := by
    obtain ⟨e,he⟩ := h
    exact (computed D E p he).1.symm ▸ e.map_mul

end GI.Abelian.Realize.PairTest
