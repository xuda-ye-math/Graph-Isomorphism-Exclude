module

public import Isomorphism.LogSquared.WideRAM.Bounds
public import Isomorphism.LogSquared.Feedback.Switch

@[expose] public section

/-!
# A fixed pair of programs for the two ports

The top reply determines whether the faithful program is invoked.
The child cost assumptions apply to reached instances only.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback

namespace Phase

variable (x : Phase)

open GI.LogSquared.CoreRAM

def TopRun (k : ℕ) (p : Program) (t : ℕ) :=
  Charge p k (header x.d (ShortRead.Second.project x.N x.r.topQuestion))
    (x.r.topReply x.z) t

def ChildRun (k : ℕ) (q : Program) (t : ℕ) :=
  ∀ y ∈ x.dispatch.requests x.f,
    Charge q k (header x.d y.val.payload.encode) (y.val.encodeReply (x.f y)) t

theorem branch {k a b : ℕ} {p q : Program}
    (top : x.TopRun k p a) (child : x.ChildRun k q b)
    (z : Bits × Bits) (hz : z ∈ x.log) :
    ∃ (tag : Bool) (data : Bits), z.1 = tag :: data ∧
      Charge (if tag then q else p) k (header x.d data) z.2 (a+b) := by
  rcases List.mem_cons.mp hz with rfl | ht
  · exact ⟨false,ShortRead.Second.project x.N x.r.topQuestion,rfl,
      fun s hs c => (top s hs c).mono (Nat.le_add_right _ _)⟩
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
  exact ⟨true,y.val.payload.encode,rfl,
    fun s hs c => (child y hy s hs c).mono (Nat.le_add_left _ _)⟩

def fee (A b t : ℕ) := 1+A*(x.d+1+x.limit+1)^b+(3+t)

theorem dispatcher (k : ℕ) (p q : Program) :
    ∃ (P : Program) (A e : ℕ), ∀ (y : Phase) (a b : ℕ),
      y.TopRun (k+1) p a → y.ChildRun (k+1) q b →
      y.deck.children P k (y.fee A e (a+b)) := by
  obtain ⟨P,A,e,run⟩ := Switch.switch (k+1) q p
  refine ⟨P,A,e,?_⟩
  intro y a b ht hc z hz
  obtain ⟨tag,data,he,h⟩ := y.branch ht hc z hz
  let u : Switch.Port := ⟨y.d,tag,data⟩
  have eq : u.wire = header y.d z.1 := by rw [he]; rfl
  have size : u.wire.length ≤ y.d+1+y.limit := by
    rw [eq,header,List.length_append,Codec.nat_length]
    exact Nat.add_le_add_left (y.questions z hz) _
  have step := run u z.2 (a+b) h
  rw [eq] at step size
  intro s hs clean
  apply (step s hs clean).mono
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right size 1) e)) _) _

end Phase

end GI.LogSquared.Wide.Wire
end
