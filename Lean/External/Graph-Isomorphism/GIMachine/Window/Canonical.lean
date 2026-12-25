module

public import GIMachine.Window.Restore
public import GIMachine.Window.Pullback

@[expose] public section

/-!
# Exact agreement with the direct solver's visible reply

The target of the machine compression routine is the right-to-left
scan on numbered permutations. An injective change of representation
preserves every membership decision, so this scan produces exactly
the list chosen by the original solver, in the same order.
-/

namespace GI.RAM.Window

open GI.Faithful GI.Faithful.Window

theorem compress_map {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Injective f) {m : List G → G → Bool} {p : List H → H → Bool}
    (hm : MembershipSpec m) (hp : MembershipSpec p) (s : List G) :
    compressWith p (s.map f) = (compressWith m s).map f := by
  induction s with
  | nil => rfl
  | cons g s ih =>
    have hh : p ((compressWith m s).map f) (f g) = true ↔ m (compressWith m s) g = true := by
      rw [hp,hm,listGroup_map,Subgroup.mem_map_iff_mem hf]
    rw [List.map_cons,compressWith,compressWith,ih]
    by_cases h : m (compressWith m s) g = true
    · rw [ite_eq_left h,ite_eq_left (hh.mpr h)]
    rw [ite_eq_right h,ite_eq_right (mt hh.mp h),List.map_cons]

theorem compress_tail {G : Type*} [Group G] {m : List G → G → Bool}
    (hm : MembershipSpec m) (s t : List G) (h : ∀ x ∈ t, x = 1) :
    compressWith m (s ++ t) = compressWith m s := by
  induction s with
  | nil =>
    rw [List.nil_append]
    induction t with
    | nil => rfl
    | cons x t ih =>
      have hx := (hm (compressWith m t) x).mpr
        (by rw [h x (List.mem_cons_self ..)]; exact Subgroup.one_mem _)
      simpa only [compressWith,ite_eq_left hx] using
        (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
  | cons x s ih => simp only [List.cons_append,compressWith,ih]

noncomputable def compact {n : ℕ} (r : Option (GeneratorCoset (Table n))) :=
  r.map fun a => GeneratorCoset.mk (compressGenerators a.generators) a.rep

variable {d : ℕ} (x : Input d)

theorem remove_extra (s : List x.cover.group) :
    x.domain.reduce (s ++ extra x) = x.domain.reduce s := by
  apply compress_tail x.domain.member_iff
  intro y hy
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hy
  rw [kernel_identity x g hg,map_one]

theorem recover_compact (t : x.Reply) (ht : (GeneratorCoset.interpret t).solutions = x.target) :
    compact (x.numberedReply t) =
      x.numberedReply (restore x (expand (x.numberedReply t))) := by
  cases t with
  | none => rfl
  | some a =>
    rw [restore,first_diagonal x (a := a) ht,Option.map_some,remove_extra]
    have he := compress_map x.cover.group.subtype x.cover.group.subtype_injective
      x.domain.member_iff groupMember_spec a.generators
    simp only [compact,Internal.numberedReply,Option.map_some,GeneratorCoset.project]
    rw [compressGenerators,he]
    rfl

theorem project_exact {r : (task x).Reply} (hr : (task x).Valid r) :
    ∃ a : Option (GeneratorCoset (Table x.degree)),
      compact a = x.numberedReply (restore x r) ∧
      (∀ z, a = some z → z.generators.length ≤ 2*(task x).n*(2*(task x).n)) ∧
      ∀ s : State, s.reg 0 = (task x).respond r → s.reg 7 = ones x.degree →
        Projection.workspace s →
        RunsTo Projection.program s
          ((s.set 0 []).set 1 ((Payload.cosetCodec x.degree).option.put a))
          ((task x).size^21) := by
  obtain ⟨t,ht,hs,hg⟩ := expanded x hr
  refine ⟨x.numberedReply t,(recover_compact x t hs).trans (by rw [ht]),?_,?_⟩
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hz
    rw [GeneratorCoset.project,List.length_map]
    exact hg _ ha
  · intro s h hd he
    refine (Projection.project_reply (x.numberedReply t) s [] ((task x).size^10)
      ((task x).size^4) ?_ ?_ ?_ hd he).mono (Projection.packet_bound x)
    · rw [List.append_nil,ht]
      exact h
    · rw [h]
      exact (task x).response_size hr
    · intro b hb
      obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hb
      rw [GeneratorCoset.project,List.length_map]
      exact (hg a ha).trans (task x).count

end GI.RAM.Window
