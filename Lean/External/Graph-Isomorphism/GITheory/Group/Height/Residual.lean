module

public import GITheory.Group.Height.Subdirect

@[expose] public section

/-!
# Canonical residuals and characteristic witnesses

Intersect all normal subgroups with a quotient at the specified level.
The quotient by the intersection has that level by subdirect closure.
It follows directly that the previous residual is a witness at the
next level when the ambient group belongs to that class.
-/

namespace GI.Height

open Subgroup Function

def Kernel (j : ℕ) (G : Type) [Group G] [Finite G] :=
  {N : Subgroup G // ∃ _ : N.Normal, At j (G ⧸ N)}

def residual (j : ℕ) (G : Type) [Group G] [Finite G] : Subgroup G :=
  ⨅ N : Kernel j G, N.val

variable {G H T : Type} [Group G] [Group H] [Group T] [Finite G] [Finite H] {j k : ℕ}

namespace residual

instance normal (j : ℕ) (G : Type) [Group G] [Finite G] : (residual j G).Normal :=
  normal_iInf_normal fun N => (N.property.choose : N.val.Normal)

theorem quotient (j : ℕ) (G : Type) [Group G] [Finite G] : At j (G ⧸ residual j G) := by
  let K (N : Kernel j G) := N.val
  have hn : ∀ N, (K N).Normal := fun N => N.property.choose
  exact At.intersection K (fun N => N.property.choose_spec)

theorem le {N : Subgroup G} [hn : N.Normal] (h : At j (G ⧸ N)) : residual j G ≤ N :=
  iInf_le (fun M : Kernel j G => M.val) ⟨N,hn,h⟩

theorem antitone (G : Type) [Group G] [Finite G] : Antitone (fun j => residual j G) :=
  fun _ _ h => le ((quotient _ _).mono h)

theorem forward (f : G →* H) (hf : Surjective f) (j : ℕ) :
    residual j G ≤ (residual j H).comap f :=
  le ((quotient j H).comap hf)

instance characteristic (j : ℕ) (G : Type) [Group G] [Finite G] :
    (residual j G).Characteristic :=
  characteristic_iff_map_le.mpr fun e => map_le_iff_le_comap.mpr (forward _ e.surjective j)

theorem zero (G : Type) [Group G] [Finite G] : residual 0 G = ⊤ := by
  have := (At.zero _).mp (quotient 0 G)
  exact top_unique fun x _ => (QuotientGroup.eq_one_iff x).mp (Subsingleton.elim _ _)

theorem bot : residual j G = ⊥ ↔ At j G := by
  constructor
  · intro h
    exact (quotient j G).equiv ((QuotientGroup.quotientMulEquivOfEq h).trans
      QuotientGroup.quotientBot)
  intro h
  exact bot_unique (le (h.equiv QuotientGroup.quotientBot.symm))

theorem witness (h : At (j+1) G) : Witness j (residual j G) := by
  obtain ⟨F,_,hw⟩ := (At.succ _ _).mp h
  have hh : Detected (j+1) (residual j G) := by
    intro x hx hn
    have hl : residual j G ≤ F.comap (MonoidHom.id G) := le hw.2.1
    exact hw.restrict surjective_id hl x hx (fun he => hn (Subtype.ext he))
  exact hh.witness (quotient j G)

end residual

theorem paid_iff {F : Subgroup G} [F.Normal] {p : F →* T} :
    Paid j p ↔ price T ≤ j ∧ ∀ d ∈ residual (j-price T) G, Controls p d := by
  constructor
  · rintro ⟨hp,D,_,ha,hc⟩
    exact ⟨hp,fun d hd => hc d (residual.le ha hd)⟩
  exact fun ⟨hp,hc⟩ => ⟨hp,_,inferInstance,residual.quotient _ _,hc⟩

end GI.Height


