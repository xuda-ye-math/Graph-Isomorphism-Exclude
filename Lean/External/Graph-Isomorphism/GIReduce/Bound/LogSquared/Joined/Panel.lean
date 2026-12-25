module

public import GIReduce.Bound.LogSquared.Joined.Width

@[expose] public section

/-!
# Restricting the late rows to active points

For every comparison, both generator lists are reduced. Projecting
onto the active points only removes members of a fiber. Thus the
natural late alphabets fit the same per-row bound as the early ones.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Joined
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Linked
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Focused Track
variable {d w u N e a t work calls : ℕ} {j v : Internal d} {c : Rules}
    {R : Frame j} {F : Frame v} {G Q : Type} [Group G] [Group Q]

variable (main : GI.CFSG) (y : Track.Ticket R e) (entry : y.frame.Entry F)
    (x : F.RowSource)
    {H : Type} [Group H] {m l : ℕ}
    {D : Window Q (x.layer true).count (F.markCount true)}
    (A : Panel D G) (B : Panel D H)
    (M : Numbered d m G) (L : Numbered d l H) (U : Numbered d F.degree Q)

include main entry in
theorem panel (hm : m+l ≤ 4 * (F.degree + F.markCount true))
    (ho : D.owner = x.owner true) :
    (A.paired B M L U).width^3 ≤ Early.degree j e ∧
    ∀ i, Nat.card ((A.paired B M L U).B.fiber i) ≤ Early.letters R := by
  have hk : (x.layer true).count ≤ F.markCount true := by
    simpa only [RowSource.Row,Fintype.card_fin] using
      Fintype.card_le_of_surjective _ (x.covers true)
  obtain ⟨hd,hf⟩ := domains main y entry
  constructor
  · have hw := width (A.paired B M L U) (ample j e).1 hd hf hm le_rfl hk le_rfl
      (((M.product L).subgroup _ _ (A.listPairs_eq B M L U)).reduced_bound)
      U.reduced_bound
    rw [Early.degree,Rows.lengthPower,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left hw 3
  intro i
  apply (Nat.card_le_card_of_injective
    (fun p : (A.twin B).fiber i =>
      (⟨p.val,p.property.1⟩ : {p : Fin (F.markCount true) // D.owner p = i}))
    (fun _ _ h => Subtype.ext (congrArg
      (fun p : {p : Fin (F.markCount true) // D.owner p = i} => p.val) h))).trans
  rw [ho]
  exact (Marks.late_fiber x i).trans (Nat.mul_le_mul
    (Nat.le_self_pow (by unfold Marks.exponent; omega) _)
    (entry.order.trans y.reached.localOrder))

end GI.LogSquared.Wide.Joined
end
