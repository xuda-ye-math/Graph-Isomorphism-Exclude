module

public import GIReduce.LogSquared.Tables.HighDimension

@[expose] public section

/-!
# Only a high-dimensional polar tag can require another construction

The continuation is called on the scanner's actual model, with its
dimension bound and its verification. Linear tags are solved here.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open Matrix GI.Tables GI.LogSquared.Models
open scoped MatrixGroups
open _root_.CFSG.Open GI.Simple.ClassicalBridge

variable {T F : Type} [Group T] [Field F] [Finite F] [DecidableEq F] [DecidableEq T]
    {b : Parameter} {d n r B E : ℕ} (D : Listing T)

variable (τ : RightAction T (Fin n)) (i : Fin n)

def chooseTag (s : CoverTable F) (t : Tag F b.m) (hc : Certified D.elements s b t)
    (hs : Sizes T F b.m) (hd : EmbedsSym d T) (hw : d^32 ≤ B)
    (hr : 10000 ≤ r) (he : n^r ≤ E)
    (more : t ≠ .sl → Refinement τ i B E) : Refinement τ i B E := by
  cases t with
  | sl => exact Linear.complete D τ i s hc hs hd hw hr he
  | _ => exact more (by nofun)

open PowerCode

def polarOnly (hd : EmbedsSym d T) (hw : d^32 ≤ B) (hb : d^16 ≤ B)
    (hr : 10000 ≤ r) (he : n^r ≤ E) (hn : B < n) (ht : E < Nat.card T)
    (x : Found D)
    (more : x.val.2 ≠ .sl → r < x.val.1.val.m → Refinement τ i B E) :
    Refinement τ i B E := by
  have : Fact x.val.1.val.p.Prime := ⟨x.val.1.fits.2.1⟩
  have : NeZero x.val.1.val.a := ⟨Nat.ne_of_gt x.val.1.fits.2.2.1⟩
  let _ := PowerCode.build x.val.1.val.p x.val.1.val.a
  let s := elements x.val.1.val.p x.val.1.val.a
  have hm := tag_bound (distinct D) (b := x.val.1.val) s x.val.2 x.property.2.1
  have hh := vector_scale (b := x.val.1.val) x.property.2.2 hd hb hn he ht hm
  exact chooseTag (distinct D) τ i (b := x.val.1.val) s x.val.2 x.property.2.1
    x.property.2.2 hd hw hr he (fun h => more h hh)

end GI.LogSquared.Star
