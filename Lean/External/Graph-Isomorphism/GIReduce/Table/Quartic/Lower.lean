module

public import GIReduce.Table.Fixed.Prefix.Price
public import GIReduce.Table.Fixed.Merge.Dispatch

@[expose] public section

/-!
# Solvable prefix traversal

Every lifted chief factor below the solvable base is abelian.
The executable branch uses its transversal directly. Agreement with
the general traversal holds for every choice of nonabelian handler,
which lets us reuse the exactness and price theorems independently.
-/

namespace GI.Tables.Fixed.Quartic

open GI.Faithful GI.ChiefStep GI.Tables.Fixed.Cost

variable {G H : Type} [Group G] [Group H] {d s k : ℕ}
    {x : ImageTask d k} {R : Numbered d s G} {r : Rates}
    (D : Projection d s x.b H x.P) (S : Scope R H) (t : Tables.Input G) (hd : 1 ≤ d)

def lower : {B U : Node x} → Prefix B U → Group.IsSolvable U.group →
    Prefix.At D R r t U → Prefix.At D R r t B
  | B, U, .one h, hu, next => fun ρ _ c =>
    let A := D.factor (B.factor U h)
    letI := A.membership S
    letI := (Pull.abelian D.project D.onto).mpr (B.chief_abelian U h hu)
    let p := A.orbits ρ
    let L := A.lifts S
    let visit := fun a u => p.abelian S r t hd L a c u (next L.action L.kernel)
    .charge (Factor.setup (t.measure R) * t.measure R ^ r.operation)
      ((p.advance S visit).bind (next p.action p.kernel))
  | _, _, .join low high, hu, next =>
    lower low (Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective high.strict.le))
      (lower high hu next)

variable {B U : Node x} (T : Prefix B U) (hu : Group.IsSolvable U.group)
    (next : Prefix.At D R r t U) (f : Replies R r t)

theorem lower_eq (M : Merge r d) :
    @lower _ _ _ _ _ _ _ _ _ _ D S t hd B U T hu next =
      @Prefix.run _ _ _ _ _ _ _ _ _ _ D S t hd M B U T next := by
  induction T with
  | @one B U h =>
    have hb := (Pull.abelian D.project D.onto).mpr (B.chief_abelian U h hu)
    funext n ρ hk c
    simp only [lower,Prefix.run,Factor.stage]
    unfold Factor.visit
    simp only [dite_eq_left hb]
  | join low high il ih =>
    funext n ρ hk c
    simp only [lower,Prefix.run]
    rw [il,ih]

theorem lower_sound (hs : Sound t f next) : Sound t f (lower D S t hd T hu next) := by
  let M : Merge r d :=
    ⟨by
      intro G H _ _ s n R S t B U _ _ A hn ρ hb a u c
      exact (Job.ofFactor A hn ρ hb a u c).listing S t hd r⟩
  have hm : M.Correct := by
    intro G H _ _ s n R S t B U _ _ A hn ρ hb a u c f hc h
    exact (Job.ofFactor A hn ρ hb a u c).listing_exact S t hd f hc h
  rw [lower_eq D S t hd T hu next M]
  intro n ρ h c
  exact T.sound D S t hd M next f hm hs ρ h c

theorem lower_compact (hs : Compressed t f next) :
    Compressed t f (lower D S t hd T hu next) := by
  let M : Merge r d := ⟨by
    intro G H _ _ s n R S t B U _ _ A hn ρ hb a u c
    exact .done none⟩
  rw [lower_eq D S t hd T hu next M]
  intro n ρ h c
  exact T.compressed D S t hd M next f hs ρ h c

theorem lower_within (hsize : Nat.card U.group ≤ t.measure R ^ 4)
    (hb : x.b ≤ t.measure R) (h : Metered t f 0 1 next)
    {n : ℕ} (ρ : RightAction H (Fin n)) (hk : B.group.comap D.project ≤ ρ.toPerm.ker)
    (z : Cells H n) (hpos : 1 ≤ n) (hn : n ≤ t.measure R ^ 4) (hz : SmallCells s z) :
    Query.Within (fun q => q.val.measure R) f (lower D S t hd T hu next ρ hk z)
      (bill R r t (L R r t ^ 61)) := by
  let M : Merge r d := ⟨by
    intro G H _ _ s n R S t B U _ _ A hn ρ hb a u c
    exact .done none⟩
  have hm : M.Priced := by
    intro G H _ _ s n R S t B U _ _ A hn ρ hb a u c f hs hp hc
    exact Charges.done _
  rw [lower_eq D S t hd T hu next M]
  exact T.within D S t hd M next f hm hu hsize hb h ρ hk z hpos hn hz

end GI.Tables.Fixed.Quartic
