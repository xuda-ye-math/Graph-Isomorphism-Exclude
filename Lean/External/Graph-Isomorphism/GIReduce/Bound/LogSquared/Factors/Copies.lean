module

public import GIReduce.Bound.LogSquared.Factors.Filter

@[expose] public section

/-!
# The surviving images are commuting copies of the original simple group

The lifted subgroups can overlap. Their common kernel acts trivially,
which suffices for the simple quotient argument on each live factor.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Factors
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)
open GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
variable {H : Type} [Group H] {n k : ℕ} {τ : RightAction H (Fin k)}
    (D : Scope R H) (ρ : RightAction H (Fin n))

variable (P : Star.Flags.Parts τ)
variable {T : Type} [Group T] [IsSimpleGroup T]

def Survives (T : Type) [Group T] (i : Fin k) : Prop :=
  ∃ q : listGroup (P.gens i) →* T, Function.Surjective q ∧ q.ker ≤ (P.original ρ i).ker

theorem nontrivial (i : Index ρ P) :
    Nontrivial (P.original ρ (name ρ P i)).range := by
  let q := P.original ρ (name ρ P i)
  by_contra h
  have hi : Subsingleton q.range := not_nontrivial_iff_subsingleton.mp h
  apply (visible ρ P _).mp (member ρ P i)
  intro g hg
  exact MonoidHom.mem_ker.mpr (congrArg Subtype.val
    (Subsingleton.elim (q.rangeRestrict ⟨g,hg⟩) 1))

theorem copies (hs : ∀ i, Survives (T := T) ρ P i)
    (hc : Pairwise fun i j => ∀ g ∈ listGroup (P.gens i), ∀ h ∈ listGroup (P.gens j),
      Commute (ρ.toPerm g) (ρ.toPerm h)) :
    (retain ρ P).Copies ρ T := by
  constructor
  · intro i
    obtain ⟨q,hq,hk⟩ := hs (name ρ P i)
    let p := P.original ρ (name ρ P i)
    have : Nontrivial p.range := nontrivial ρ P i
    obtain ⟨u,_⟩ := Simple.equiv_of_kernel_le q hq p.rangeRestrict p.rangeRestrict_surjective
      (hk.trans p.ker_rangeRestrict.ge)
    exact ⟨u⟩
  intro i j hij
  rintro _ ⟨g,rfl⟩ _ ⟨h,rfl⟩
  exact hc (fun e => hij (injective ρ P e)) g.val g.property h.val h.property

end GI.LogSquared.Wide.Factors
end
