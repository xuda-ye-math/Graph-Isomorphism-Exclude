module

public import GIE.Routes.Subdivision

@[expose] public section

/-! # An oriented family of paths with disjoint interiors -/

noncomputable section
namespace GIE.Drawing

open Finset GIE.Flow GIE.Density
open scoped Classical
variable {V I : Type} {G : SimpleGraph V} {X : Finset V} {E : Finset I}
variable {l r : I → V} {T : I → Finset V} {h : ℕ}

/-- We allow both orientations of a single edge. They count separately in
the oriented density bound, but no ordered pair can occur twice. -/
structure Diagram (G : SimpleGraph V) (X : Finset V) (E : Finset I)
    (l r : I → V) (T : I → Finset V) : Prop where
  left : ∀ i ∈ E, l i ∈ X
  right : ∀ i ∈ E, r i ∈ X
  distinct : ∀ i ∈ E, l i ≠ r i
  unique : ∀ i ∈ E, ∀ j ∈ E, l i = l j → r i = r j → i = j
  clear : ∀ i ∈ E, Disjoint (T i) X
  apart : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → Disjoint (T i) (T j)
  route : ∀ i ∈ E, ∃ p : G.Walk (l i) (r i),
    ∀ z ∈ p.support, z = l i ∨ z = r i ∨ z ∈ T i

def graph (X : Finset V) (E : Finset I) (l r : I → V) : SimpleGraph ↥X where
  Adj x y := x ≠ y ∧ ∃ i ∈ E,
    (l i = x.val ∧ r i = y.val) ∨ (l i = y.val ∧ r i = x.val)
  symm := ⟨by
    rintro _ _ ⟨n,i,e,c⟩
    exact ⟨n.symm,i,e,c.symm⟩⟩
  loopless := ⟨fun _ n => n.1 rfl⟩

namespace Diagram

variable {x y : ↥X}

theorem step (d : Diagram G X E l r T) (a : (graph X E l r).Adj x y) :
    ∃ p : G.Walk x.val y.val, ∃ i ∈ E, (l i = x.val ∨ l i = y.val) ∧
      (r i = x.val ∨ r i = y.val) ∧ ∀ z ∈ p.support, z = x.val ∨ z = y.val ∨ z ∈ T i := by
  obtain ⟨_,i,e,m⟩ := a
  obtain ⟨p,q⟩ := d.route _ e
  rcases m with ⟨u,v⟩|⟨u,v⟩
  · rw [← u,← v]
    exact ⟨p,i,e,.inl rfl,.inr rfl,q⟩
  · rw [← u,← v]
    refine ⟨p.reverse,i,e,.inr rfl,.inl rfl,fun z h => ?_⟩
    rw [SimpleGraph.Walk.support_reverse,List.mem_reverse] at h
    exact (q z h).elim (fun a => .inr (.inl a)) (fun b => b.imp_right Or.inr)

def via (p : (graph X E l r).Walk x y) (v : V) := ∃ a ∈ p.support, a.val = v

theorem follow (d : Diagram G X E l r T) (p : (graph X E l r).Walk x y) :
    ∃ q : G.Walk x.val y.val, ∀ z ∈ q.support,
      via p z ∨ ∃ i ∈ E, z ∈ T i ∧ via p (l i) ∧ via p (r i) := by
  induction p with
  | nil => exact ⟨.nil, by simp [via]⟩
  | @cons x y w a p ih =>
    obtain ⟨b,i,e,u,v,g⟩ := d.step a
    obtain ⟨q,f⟩ := ih
    let s := SimpleGraph.Walk.cons a p
    have ax : via s x.val := ⟨x,s.start_mem_support,rfl⟩
    have inc {z} : via p z → via s z := by
      rintro ⟨t,h,rfl⟩
      exact ⟨t,List.mem_cons_of_mem _ h,rfl⟩
    have ay := inc (show via p y.val from ⟨y,p.start_mem_support,rfl⟩)
    have both {z} (u : z = x.val ∨ z = y.val) : via s z := by
      rcases u with rfl|rfl
      · exact ax
      · exact ay
    refine ⟨b.append q,fun z h => ?_⟩
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h with t|t
    · rcases g z t with rfl|rfl|m
      · exact .inl ax
      · exact .inl ay
      · exact .inr ⟨i,e,m,both u,both v⟩
    · rcases f z t with c|⟨j,hj,l,h₁,h₂⟩
      · exact .inl (inc c)
      · exact .inr ⟨j,hj,l,inc h₁,inc h₂⟩

end Diagram

end GIE.Drawing
