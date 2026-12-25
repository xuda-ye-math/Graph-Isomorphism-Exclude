module

public import GIReduce.Abelian.Preliminary.Normalize
public import GIReduce.Algebra.Finite.Transport.Result
public import GIReduce.Query

@[expose] public section

/-!
# A single normalized preliminary request

The child request is fixed before inspecting the reply. Translating
a successful answer changes only its representative and preserves
the length of the generator list for every service response.
-/

namespace GI.Abelian.Preliminary.Request

open GI.Faithful GI.FiniteAlgebra.Transport GI.FiniteAlgebra.Dispatch

variable {H G Q I : Type*} [Group H] [Group G] [Group Q]
  {K : I → Type*} [∀ i, Group (K i)] (r : Request H)
  (θ : H →* Q) (L : Lifts θ r.left)

def restore (t : (r.rebase θ L).Reply) : r.Reply :=
  Result.shift (MonoidHom.id H) (r.anchor θ L) t

theorem restore_length (t : (r.rebase θ L).Reply) (n : ℕ)
    (ht : ∀ b, t = some b → b.generators.length ≤ n)
    (u : GeneratorCoset H) (hu : r.restore θ L t = some u) :
    u.generators.length ≤ n := by
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp hu
  rw [List.length_map]
  exact ht b hb

def dialogue : Query (@Request.Reply H) r.Reply :=
  .ask (r.rebase θ L) (fun t => .done (r.restore θ L t))

variable (R : ∀ x : Request H, x.Reply)

theorem single_request : (r.dialogue θ L).requests R = [r.rebase θ L] := rfl

variable (q : H →* G) (π : G →* Q) (hθ : θ = π.comp q) (hfull : r.left.map θ = ⊤)

include hθ hfull

theorem rebase_answer (t : (r.rebase θ L).Reply) (ht : (r.rebase θ L).Good q t) :
    r.Good q (r.restore θ L t) := by
  unfold Good restore
  rw [Result.shift_exact,← r.rebase_target θ L q π hθ hfull,← ht,
    Set.image_image,Set.image_image]
  simp only [MonoidHom.id_apply,map_mul]

theorem dialogue_correct (e : π.ker ≃* (∀ i, K i)) (ha : Covers π e (r.left.map q))
    (hb : Independent π e (r.right.map q))
    (hR : ∀ x ∈ (r.dialogue θ L).requests R, x.Normalized q π e → x.Good q (R x)) :
    r.Good q ((r.dialogue θ L).run R) :=
  r.rebase_answer θ L q π hθ hfull _ (hR _ List.mem_cons_self
    (r.rebase_direct θ L q π hθ hfull e ha hb))

end GI.Abelian.Preliminary.Request
