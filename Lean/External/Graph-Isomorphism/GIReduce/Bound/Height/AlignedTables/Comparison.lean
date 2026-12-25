module

public import GIReduce.Bound.Height.AlignedTables.Numbered
public import GIReduce.Bound.Height.AlignedTables.Trial
public import GIReduce.Bound.Height.Align.Pack

@[expose] public section

/-!
# Decoding a paired comparison by projection and right translation
-/

namespace GI.Faithful.Linked.Panel

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

variable {G H Q Y : Type} [Group G] [Group H] [Group Q] [Group Y]
    {d m l s k n a t : ℕ} {D : Window Q k n} (P : Panel D G) (R : Panel D H)
    (M : Numbered d m G) (N : Numbered d l H) (U : Numbered d s Q)
    {j : Internal d} {F : Frame j} (data : (P.paired R M N U).Displayed F a)
    (u v : Perm n) (B : Numbered d t Y) (π : P.Pairs R →* Y) (z : Y)

def trial : Trial F a Y t :=
  .call (P.paired R M N U) data u⁻¹ v⁻¹ B (fun w => w.map (translateAlong π z))

theorem trial_exact (hp : P.Complete) (hr : R.Complete)
    (hu : ∀ p, ¬ D.active p → u p = p) (hv : ∀ p, ¬ D.active p → v p = p) :
    (P.trial R M N U data u v B π z).Exact ((fun g => π g * z) '' P.Joined R u v) := by
  refine ⟨P.passes R M N U hp hr,?_⟩
  intro w hw
  have he : values w = P.Joined R u v := hw.trans (P.equalizer R u v hu hv)
  rw [← he]
  cases w with
  | none => exact (Set.image_empty _).symm
  | some w => exact translateAlong_exact π z w

end GI.Faithful.Linked.Panel

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Faithful.Linked

variable {G H Q : Type} [Group G] [Group H] [Group Q] {d a m l : ℕ}
    {j : Internal d} {F : Frame j} (x : F.RowSource) (ord : Simple.ExceptionalOrder.{0} d a)
    {D : Window Q (x.layer true).count (F.markCount true)}
    (P : Panel D G) (R : Panel D H)
    (M : Numbered d m G) (N : Numbered d l H) (U : Numbered d F.degree Q)

include ord in
theorem comparison_displayed
    (hm : m+l ≤ 4 * (F.degree + F.markCount true))
    (ho : D.owner = x.owner true)
    (ht : Nat.clog 2 (Nat.card Q) ≤ F.topLog) : (P.paired R M N U).Displayed F a := by
  have hk : (x.layer true).count ≤ F.markCount true := by
    simpa only [Row,Fintype.card_fin] using Fintype.card_le_of_surjective _ (x.covers true)
  refine P.displayed R M N U ord hm le_rfl hk le_rfl ?_ ht
  intro i
  rw [ho]
  exact (x.display_bounded true ord).width i

end GI.Faithful.Ordinary.Frame.RowSource
