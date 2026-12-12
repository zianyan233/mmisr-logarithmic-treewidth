import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! Independent sets, nested TAR steps, and separating partitions. -/
namespace MaxMin
open Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S T U : Finset V}

def IsInd (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → ¬G.Adj x y

omit [DecidableEq V] in
theorem IsInd.mono (h : IsInd G S) (sub : T ⊆ S) : IsInd G T :=
  fun _ hx _ hy => h (sub hx) (sub hy)

theorem IsInd.join (h : IsInd G S) (k : IsInd G T)
    (cross : ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ T → ¬G.Adj x y) : IsInd G (S ∪ T) := by
  intro x hx y hy a
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact h hx hy a
  · exact cross hx hy a
  · exact cross hy hx a.symm
  · exact k hx hy a

def Eligible (G : SimpleGraph V) (p : ℕ) (A : Finset V) := IsInd G A ∧ p ≤ A.card

inductive TAR (G : SimpleGraph V) (p : ℕ) : Finset V → Finset V → Prop where
  | step {I J} (hi : Eligible G p I) (hj : Eligible G p J)
      (nested : I ⊆ J ∨ J ⊆ I) : TAR G p I J
  | trans {I J K} (h : TAR G p I J) (k : TAR G p J K) : TAR G p I K

variable {p : ℕ}

omit [DecidableEq V] in
theorem TAR.symm (h : TAR G p S T) : TAR G p T S := by
  induction h with
  | step a b c => exact .step b a c.symm
  | trans _ _ i j => exact .trans j i

omit [DecidableEq V] in
theorem TAR.ends (h : TAR G p S T) : Eligible G p S ∧ Eligible G p T := by
  induction h with
  | step a b _ => exact ⟨a,b⟩
  | trans _ _ i j => exact ⟨i.1,j.2⟩

theorem TAR.via_union (h : IsInd G (S ∪ T)) (a : p ≤ S.card) (b : p ≤ T.card) :
    TAR G p S T := by
  have e : Eligible G p (S ∪ T) := ⟨h,a.trans (card_le_card subset_union_left)⟩
  exact .trans (.step ⟨h.mono subset_union_left,a⟩ e (.inl subset_union_left))
    (.step e ⟨h.mono subset_union_right,b⟩ (.inr subset_union_right))

structure Cut (G : SimpleGraph V) where
  wall : Finset V
  parts : Finset (Finset V)
  away : ∀ ⦃C⦄, C ∈ parts → ∀ ⦃x⦄, x ∈ C → x ∉ wall
  unique : ∀ x ∉ wall, ∃! C, C ∈ parts ∧ x ∈ C
  fringe : ∀ ⦃C⦄, C ∈ parts → ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∉ C → G.Adj x y → y ∈ wall

namespace Cut
variable (X : Cut G)

omit [DecidableEq V] in
theorem distinct {C D : Finset V} (hc : C ∈ X.parts) (hd : D ∈ X.parts)
    (hne : C ≠ D) : Disjoint C D := by
  rw [disjoint_left]
  intro x hx hy
  exact hne ((X.unique x (X.away hc hx)).unique ⟨hc,hx⟩ ⟨hd,hy⟩)

theorem total (A : Finset V) :
    (A ∩ X.wall).card + (∑ C ∈ X.parts, (A ∩ C).card) = A.card := by
  have e : ∑ C ∈ X.parts, ((A \ X.wall) ∩ C).card = (A \ X.wall).card * 1 := by
    apply sum_card_inter
    intro x hx
    obtain ⟨C, h, hu⟩ := X.unique x (mem_sdiff.mp hx).2
    exact card_eq_one.mpr ⟨C, by
      ext D
      simp only [mem_filter,mem_singleton]
      exact ⟨fun hd => hu D hd,fun hd => hd ▸ h⟩⟩
  have eq : ∀ C ∈ X.parts, A ∩ C = (A \ X.wall) ∩ C := by
    intro C hc
    ext x
    simp only [mem_inter, mem_sdiff]
    exact ⟨fun h => ⟨⟨h.1, X.away hc h.2⟩, h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [sum_congr rfl (fun C h => congrArg Finset.card (eq C h)), e, mul_one]
  exact card_inter_add_card_sdiff A X.wall

theorem splice {C : Finset V} (hc : C ∈ X.parts) (h : IsInd G S) (k : IsInd G T)
    (hwall : S ∩ X.wall ⊆ T) :
    IsInd G ((S \ C) ∪ (T ∩ C)) := by
  apply (h.mono sdiff_subset).join (k.mono inter_subset_left)
  intro x hx y hy a
  have bx := X.fringe hc (mem_inter.mp hy).2 (mem_sdiff.mp hx).2 a.symm
  exact k (hwall (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,bx⟩)) (mem_inter.mp hy).1 a

end Cut
end MaxMin

