module

public import GIReduce.Bound.LogSquared.Series.Pair

@[expose] public section

/-!
# Unreachable pairs and alignment by one transporter
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Series
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)
open GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
variable {H : Type} [Group H] {n k : ℕ} {τ : RightAction H (Fin k)}
    (D : Scope R H) (ρ : RightAction H (Fin n))

variable {S} (h : Labels.Margin S F c w u N) (fee : ℕ) (f : Inputs F c w u)

variable {σ : RightAction H (Fin k)} {ρ : RightAction H (Fin n)}
    (p : Layer ρ σ) (call : Fin k → H → Dialogue F c w u (Answer H))
    {m : Meter} {limit : ℕ} {T : Table H (Fin n)} {pre : Prop}
    (hc : ∀ a v, Report f m s limit (call a v) pre (p.table T a (σ.act a v)))

def align (a b : Fin k) : Dialogue F c w u (Answer H) :=
  .charge fee (match transporter D.base σ a b with
    | none => .done none
    | some z => call a z.rep)

include hc in
theorem align_trace (a b : Fin k) :
    Report f m s (m.read fee 0 + limit) (align D fee (σ := σ) call a b) pre (p.table T a b) := by
  have ht := transporter_exact D.base σ a b
  unfold align
  cases he : transporter D.base σ a b with
  | none =>
    rw [he] at ht
    refine ⟨?_,fun _ e => by contradiction,fun _ _ => ?_⟩
    · rw [Meter.charge,Meter.done,Nat.add_zero]
      exact Nat.le_add_right _ _
    ext g
    exact iff_of_false id (fun hg => show g ∈
      (GeneratorCoset.interpret (none : Answer H)).solutions from ht.symm ▸
        (show g ∈ {x | σ.act a x = b} from ((p.table_iff _ _ _ _).mp hg).1))
  | some z =>
    rw [he] at ht
    have hz : σ.act a z.rep = b := Set.ext_iff.mp ht z.rep |>.mp (mem_rightSet_self _ _)
    have hp := hc a z.rep
    rw [hz] at hp
    exact ⟨(Meter.charge fee f m _).le.trans (Nat.add_le_add_left hp.1 _),hp.2⟩


end GI.LogSquared.Wide.Series
end
