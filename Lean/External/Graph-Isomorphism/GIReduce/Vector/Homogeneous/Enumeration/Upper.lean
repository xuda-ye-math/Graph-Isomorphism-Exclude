module

public import GIReduce.Vector.Homogeneous.Enumeration.Padding.Lift
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Abelian.Lower
public import GIReduce.Table.Fixed.Prefix.Service
public import GIReduce.Table.Quartic.Prepare

@[expose] public section

/-!
# The mixed row solver above the radical

Compute a stabilizer marking in the primitive image for each row
orbit. Pull it back to the caller's subgroup and add the inert labels
for the sparse clusters. Thus even on an unrestricted cover the natural
clusters go to bounded wreath calls and the others to short lists.
-/

namespace GI.Vector.Homogeneous.Terminal.Row.Enumeration

open GI.Faithful GI.Tables GI.Tables.Label GI.Tables.Fixed GI.Tables.Fixed.Radical

variable {G H L : Type} [Group G] [Group H] [Group L] {d k l s n a : ℕ}
    {x : ImageTask d l} {R : Numbered k s G}
    (D : Projection k s x.b H x.P) (S : Scope R H) (r : Rates) (t : Tables.Input G)
    (hd : 5 ≤ d) (hk : d ≤ k) (aut : GI.Simple.ExceptionalAut.{0} d a) (z : Done x a)

section

variable (τ : RightAction H (Fin n)) (hb : z.base.group.comap D.project ≤ τ.toPerm.ker)
    (i : Fin n)

abbrev marks := z.marking hd (D.descendRows τ hb) (D.descend_ker τ hb) i

include aut in
theorem mode :
    Mixed (marks D hd z τ hb i).layer (marks D hd z τ hb i).active d (localWidth n (narrow d a)) :=
  Combine.mixed hd _ _ _ _ ((LocalCap.narrow_bound aut).mono (le_max_left _ _)) (le_max_right _ _)

def restriction :=
  Padding.lift D (marks D hd z τ hb i) τ hb hk (mode D hd aut z τ hb i)
    (z.restriction hd _ _ i (LocalCap.narrow_bound aut))

end

def orbit : OrbitSolver R r t (z.base.group.comap D.project) :=
  fun τ hb i c =>
    .charge (((Prefix.majorant r a).eval (Scales.mk d).P (t.measure R)) ^ 40)
      ((restriction D hd hk aut z τ hb i).solve S r t (by omega) c)

def upper : At D R r t z.base :=
  OrbitSolver.all S t (by omega) (orbit D S r t hd hk aut z)

variable (f : Replies R r t)

theorem orbit_sound : OrbitSolver.SoundOnOrbits t (orbit D S r t hd hk aut z) f := by
  intro n τ hb i c ht hc hv
  dsimp only [orbit,Valid,Query.requests] at hv
  dsimp only [orbit,Query.run]
  exact (restriction D hd hk aut z τ hb i).solve_exact S r t (by omega) c f ht hc hv

theorem upper_sound : Fixed.Sound t f (upper D S r t hd hk aut z) :=
  OrbitSolver.sound S t _ _ f (orbit_sound D S r t hd hk aut z f)

theorem upper_compact : Compressed t f (upper D S r t hd hk aut z) :=
  OrbitSolver.compressed _ _ _ _ _

theorem upper_safe (μ : G →* L) (hi : μ.ker ≤ S.embed.range)
    (hf : μ.ker.comap S.embed ≤ D.project.ker) :
    GuardedSolver d μ S (upper D S r t hd hk aut z) := by
  intro n ρ hρ c hc hv
  refine Guarded.charge (Guarded.bind (Guarded.fill fun i => ?_)
    fun f h => Guarded.impose S (by omega) _ r t hi _ ?_)
  · unfold OrbitSolver.one
    refine Guarded.charge (Guarded.restriction S r t (by omega) hk
      (restriction D hd hk aut z _ _ _) _ rfl (Padding.choices D _ (mode D hd aut z _ _ _))
      _ μ hi (hf.trans (Padding.visible D _ _)) (Roster.transitive _ _ _ _ _)
      ((OrbitSolver.roster S ρ i).compatible hc) ?_)
    exact fun _ _ => hv _ _
  intro y hy
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
  have he := OrbitSolver.exact_one S t (orbit D S r t hd hk aut z) ρ hρ c i f
    (orbit_sound D S r t hd hk aut z f) hc h
  rw [show _ = _ from he]
  intro g a hg ha j
  rw [RightAction.act_mul,(RightAction.ker_iff_fixed _ _).mp
    (OrbitSolver.kernel S ρ hρ i (D.project.ker_le_comap _ (hf ha)))]
  exact hv _ _ (hg j) ha

end GI.Vector.Homogeneous.Terminal.Row.Enumeration
