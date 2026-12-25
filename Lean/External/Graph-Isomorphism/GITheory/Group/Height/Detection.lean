module

public import GITheory.Group.Height.Quotient
public import GITheory.Group.Simple.Diagonal

@[expose] public section

/-!
# A test for a layer witness using a separating family

Checking a family of simple maps suffices if it distinguishes all
nonidentity elements in the commutator subgroup. Every simple
nonabelian quotient then has the same kernel as a checked map.
-/

namespace GI.Height

open Function

variable {G H S T : Type} [Group G] [Group H] [Group S] [Group T]
    {F : Subgroup G} [F.Normal] {d : G} {j : ℕ}

theorem Controls.equiv {p : F →* S} {q : F →* T} (h : Controls p d)
    (e : S ≃* T) (he : ∀ x, e (p x) = q x) : Controls q d := by
  constructor
  · intro x hx
    have hs : p x = 1 := e.injective ((he _).trans (hx.trans (map_one e).symm))
    rw [← he,h.kernel _ hs,map_one]
  intro ht
  obtain ⟨s,hs⟩ := h.inner ((typeI_congr e).mpr ht)
  exact ⟨e s,fun x => by rw [← he,hs,map_mul,map_mul,map_inv,he]⟩

variable [Finite G]

theorem Paid.equiv {p : F →* S} {q : F →* T} (h : Paid j p)
    (e : S ≃* T) (he : ∀ x, e (p x) = q x) : Paid j q := by
  obtain ⟨hp,D,hd,ha,hc⟩ := h
  refine ⟨(price_congr e).ge.trans hp,D,hd,?_,fun d hg => (hc d hg).equiv e he⟩
  rwa [← price_congr e]

def Detected (j : ℕ) (F : Subgroup G) [F.Normal] :=
  ∀ x : F, x ∈ commutator F → x ≠ 1 →
    ∃ (T : Type) (_ : Group T) (_ : Finite T) (_ : IsSimpleGroup T) (_ : Group.IsPerfect T)
      (p : F →* T), Surjective p ∧ Paid j p ∧ p x ≠ 1

theorem Witness.detected (h : Witness j F) : Detected (j+1) F := by
  intro x hx hn
  by_contra! ha
  apply hn (h.1 x hx ?_)
  intro T _ _ _ p hp
  have : Finite T := Finite.of_surjective _ hp
  exact ha T inferInstance inferInstance inferInstance inferInstance p hp (h.2.2 T p hp)

theorem Detected.layer (h : Detected j F) : Layer F := by
  intro x hx hd
  by_contra hn
  obtain ⟨T,_,_,_,_,p,hp,_,he⟩ := h x hx hn
  exact he (hd T p hp)

theorem Detected.paid (h : Detected j F) [IsSimpleGroup T] [Group.IsPerfect T]
    (p : F →* T) (hp : Surjective p) : Paid j p := by
  by_contra hn
  let s := {K : Subgroup F | K = commutator F ∨
    ∃ (S : Type) (_ : Group S) (_ : Finite S) (_ : IsSimpleGroup S) (_ : Group.IsPerfect S)
      (q : F →* S), Surjective q ∧ Paid j q ∧ K = q.ker}
  have hnorm (K : Subgroup F) (hk : K ∈ s) : K.Normal := by
    rcases hk with rfl|⟨S,_,_,_,_,q,_,_,rfl⟩ <;> infer_instance
  have hfull (K : Subgroup F) (hk : K ∈ s) : K.map p = ⊤ := by
    rcases hk with rfl|⟨S,_,_,_,_,q,hq,hh,rfl⟩
    · rw [map_commutator_eq,MonoidHom.range_eq_top.mpr hp,← commutator_def,
        Group.IsPerfect.commutator_eq_top]
    apply Simple.map_ker_eq_top p hp q
    intro hl
    obtain ⟨e,he⟩ := Simple.equiv_of_kernel_le q hq p hp hl
    exact hn (hh.equiv e he)
  have : Finite (Subgroup F) :=
    Finite.of_injective (fun K : Subgroup F => (K : Set F)) SetLike.coe_injective
  have hf := Simple.normal_images p hp id s (Set.toFinite s) hnorm hfull
  have hb : (⨅ K ∈ s, id K) = ⊥ := by
    apply bot_unique
    intro x hx
    have hall (K : Subgroup F) (hk : K ∈ s) : x ∈ K :=
      Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hx K) hk
    apply Subgroup.mem_bot.mpr
    by_contra hne
    obtain ⟨S,hs,hs',hs'',hs''',q,hq,hh,he⟩ := h x (hall _ (Or.inl rfl)) hne
    exact he (hall _ (Or.inr ⟨S,hs,hs',hs'',hs''',q,hq,hh,rfl⟩))
  rw [hb,Subgroup.map_bot] at hf
  exact bot_ne_top hf

theorem Detected.witness (h : Detected (j+1) F) (ha : At j (G ⧸ F)) : Witness j F :=
  ⟨h.layer,ha,fun _ _ _ _ _ p hp => h.paid p hp⟩

end GI.Height



