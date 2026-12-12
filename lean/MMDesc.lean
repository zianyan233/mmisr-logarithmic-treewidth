import MMOpt
import MMRoute

/-! A descriptor is a maximum extension at a cut, or a free bank.
The edge test only uses the descriptors, fixed traces and the MIS oracle. -/
namespace MaxMin
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

inductive Desc (G : SimpleGraph V)
  | cut (X : Cut G) (H : Finset V)
  | bank (B : Finset V)

namespace Desc

def rep : Desc G → Finset V
  | .cut _ H => H
  | .bank B => B

def wall : Desc G → Finset V
  | .cut X _ => X.wall
  | .bank _ => ∅

noncomputable def banned : Desc G → Finset V
  | .cut _ _ => ∅
  | .bank B => neighbors G B

def toll (q : ℕ) : Desc G → ℕ
  | .cut _ _ => 0
  | .bank _ => 2*q

def Covers (p q : ℕ) (U : Finset V) : Desc G → Prop
  | .cut X H => Opt G univ X.wall (U ∩ X.wall) H ∧
      ∀ C ∈ X.parts, (U ∩ C).card ≤ q
  | .bank B => Eligible G p B ∧ (U ∩ neighbors G B).card ≤ 2*q

def Via (p q : ℕ) (D : Finset V) : Desc G → Prop
  | .cut X H => IsInd G H ∧ p - 4*q + q ≤ X.score H D q
  | .bank B => Eligible G p B ∧ p - 4*q ≤ D.card

variable {U W S Z R D : Finset V} {p q : ℕ} {a b : Desc G}

omit [Fintype V] [DecidableEq V] in
theorem toll_le (a : Desc G) (q : ℕ) : a.toll q ≤ 2*q := by cases a <;> simp [toll]

theorem Covers.locality (h : a.Covers p q U) (s : S ⊆ U) :
    (S ∩ a.banned).card ≤ a.toll q := by
  cases a with
  | cut X H => simp [banned,toll]
  | bank B => exact le_trans (card_le_card (inter_subset_inter_right s)) h.2

theorem Covers.eligible (h : a.Covers p q U) (i : IsInd G U) (c : p ≤ U.card) :
    Eligible G p a.rep := by
  cases a with
  | cut X H => exact ⟨h.1.ind,c.trans (h.1.best U i (subset_univ _) rfl)⟩
  | bank B => exact h.1

theorem Via.valid (h : a.Via p q D) (ind : IsInd G D) (dom : ∀ x ∈ D, x ∉ a.banned) :
    TAR G (p-4*q) a.rep D := by
  cases a with
  | cut X H => exact X.route h.1 ind h.2
  | bank B =>
    apply TAR.via_union _ (le_trans (Nat.sub_le ..) h.1.2) h.2
    exact h.1.1.join ind fun x hx y hy edge =>
      dom y hy (mem_neighbors.mpr ⟨x,hx,edge.symm⟩)

theorem Covers.relay (h : a.Covers p q U) (i : IsInd G U) (s : W ⊆ U) (r : W ⊆ R)
    (z : a.wall ⊆ Z) (best : Opt G R Z (W ∩ Z) D)
    (pp : 4*q ≤ p) (l : p ≤ W.card + a.toll q + 2*q) : a.Via p q D := by
  have iw := i.mono s
  have lc := best.best _ iw r rfl
  cases a with
  | bank B =>
    simp only [toll] at l
    exact ⟨h.1, by omega⟩
  | cut X H =>
    change X.wall ⊆ Z at z
    simp only [toll] at l
    have sub : W ∩ X.wall ⊆ H ∩ D := by
      intro x hx
      obtain ⟨w,u⟩ := mem_inter.mp hx
      have h1 : x ∈ H ∩ X.wall := by rw [h.1.exactTrace]; exact mem_inter.mpr ⟨s w,u⟩
      have h2 : x ∈ D ∩ Z := by rw [best.exactTrace]; exact mem_inter.mpr ⟨w,z u⟩
      exact mem_inter.mpr ⟨(mem_inter.mp h1).1,(mem_inter.mp h2).1⟩
    have le : ∀ C, (W ∩ C).card ≤ (U ∩ C).card :=
      fun _ => card_le_card (inter_subset_inter_right s)
    have sc : W.card ≤ X.score H D q :=
      X.score_bound q sub (fun C hc => (le C).trans (h.2 C hc))
        (fun C hc => (le C).trans (h.1.dominates X (Subset.refl _) i (subset_univ _) hc))
        (fun _ hc => best.dominates X z iw r hc)
    exact ⟨h.1.ind, by omega⟩


noncomputable def domain (a b : Desc G) : Finset V := univ \ (a.banned ∪ b.banned)

def Link (o : Oracle G) (p q : ℕ) (a b : Desc G) : Prop :=
  ∃ T : Finset V, T.card ≤ p ∧ Valid G (domain a b) (a.wall ∪ b.wall) T ∧
    a.Via p q (o.run (domain a b) (a.wall ∪ b.wall) T) ∧
    b.Via p q (o.run (domain a b) (a.wall ∪ b.wall) T)

variable {o : Oracle G}

theorem Link.sound (h : Link o p q a b) : TAR G (p-4*q) a.rep b.rep := by
  obtain ⟨T,_,ht,u,v⟩ := h
  have g := o.spec ht
  exact .trans (u.valid g.ind fun _ hx => fun b1 =>
    (mem_sdiff.mp (g.inDom hx)).2 (mem_union_left _ b1))
    (v.valid g.ind fun _ hx => fun b2 =>
    (mem_sdiff.mp (g.inDom hx)).2 (mem_union_right _ b2)).symm

theorem link_of_common (o : Oracle G) {U' : Finset V} (pp : 4*q ≤ p)
    (ha : a.Covers p q U) (hb : b.Covers p q U')
    (ia : IsInd G U) (ib : IsInd G U') (sa : S ⊆ U) (sb : S ⊆ U') (sp : S.card = p) :
    Link o p q a b := by
  let W := S \ (a.banned ∪ b.banned)
  let Z := a.wall ∪ b.wall
  have sw : W ⊆ S := sdiff_subset
  have iw := ia.mono (sw.trans sa)
  have inR : W ⊆ domain a b := fun _ hx => mem_sdiff.mpr
    ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
  have ok : Valid G (domain a b) Z (W ∩ Z) :=
    ⟨iw.mono inter_subset_left, inter_subset_left.trans inR, inter_subset_right⟩
  have bp : (W ∩ Z).card ≤ p :=
    (card_le_card (inter_subset_left.trans sw)).trans sp.le
  have e : S ∩ (a.banned ∪ b.banned) = (S ∩ a.banned) ∪ (S ∩ b.banned) := by ext; grind
  have split : W.card + (S ∩ (a.banned ∪ b.banned)).card = p :=
    (card_sdiff_add_card_inter S _).trans sp
  rw [e] at split
  have c := card_union_le (S ∩ a.banned) (S ∩ b.banned)
  have l1 := ha.locality sa
  have l2 := hb.locality sb
  have t1 := toll_le a q
  have t2 := toll_le b q
  exact ⟨W ∩ Z,bp,ok,ha.relay ia (sw.trans sa) inR subset_union_left (o.spec ok) pp (by omega),
    hb.relay ib (sw.trans sb) inR subset_union_right (o.spec ok) pp (by omega)⟩

end Desc
end MaxMin

