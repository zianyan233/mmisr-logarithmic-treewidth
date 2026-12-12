import MMDesc

/-! Graph search on the descriptors, including start and end banks. -/
namespace MaxMin
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

def Deck (G : SimpleGraph V) (p q : ℕ) (A : Finset (Desc G)) : Prop :=
  ∀ U, IsInd G U → p ≤ U.card → U.card ≤ 2*p → ∃ a ∈ A, a.Covers p q U

inductive Walk (o : Oracle G) (p q : ℕ) (A : Finset (Desc G)) :
    Desc G → Desc G → Prop
  | edge {a b} (ha : a ∈ A) (hb : b ∈ A) (e : Desc.Link o p q a b) : Walk o p q A a b
  | trans {a b c} (ab : Walk o p q A a b) (bc : Walk o p q A b c) : Walk o p q A a c

variable {p q : ℕ} {A : Finset (Desc G)} {o : Oracle G} {a b : Desc G}
variable {I J S T U W : Finset V}

theorem Walk.sound (h : Walk o p q A a b) : TAR G (p-4*q) a.rep b.rep := by
  induction h with
  | edge _ _ e => exact e.sound
  | trans _ _ r s => exact .trans r s

theorem Walk.lift (o : Oracle G) (d : Deck G p q A) (pp : 4*q ≤ p)
    (h : TAR G p I J) (ha : a ∈ A) (hb : b ∈ A)
    (ia : IsInd G U) (ib : IsInd G W) (ca : a.Covers p q U) (cb : b.Covers p q W)
    (s : S ⊆ U) (t : T ⊆ W) (si : S ⊆ I) (tj : T ⊆ J)
    (cs : S.card = p) (ct : T.card = p) : Walk o p q A a b := by
  induction h generalizing a b S T U W with
  | @step I J hi hj nest =>
    have i : IsInd G (S ∪ T) := by
      rcases nest with h | h
      · exact hj.1.mono (union_subset (si.trans h) tj)
      · exact hi.1.mono (union_subset si (tj.trans h))
    have lo : p ≤ (S ∪ T).card := cs.ge.trans (card_le_card subset_union_left)
    have hi' : (S ∪ T).card ≤ 2*p := by have := card_union_le S T; omega
    obtain ⟨c,hc,cc⟩ := d _ i lo hi'
    exact .trans (.edge ha hc (Desc.link_of_common o pp ca cc ia i s subset_union_left cs))
      (.edge hc hb (Desc.link_of_common o pp cc cb i ib subset_union_right t ct))
  | @trans I J K ij jk left right =>
    obtain ⟨P,ps,pc⟩ := exists_subset_card_eq ij.ends.2.2
    have i := ij.ends.2.1.mono ps
    obtain ⟨c,hc,cc⟩ := d P i pc.ge (by omega)
    exact .trans (left ha hc ia i ca cc s (Subset.refl _) si ps cs pc)
      (right hc hb i ib cc cb (Subset.refl _) t ps tj pc ct)

theorem Eligible.bank (h : Eligible G p I) (q : ℕ) : (Desc.bank (G:=G) I).Covers p q I := by
  have e : I ∩ neighbors G I = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨x1,x2⟩ := mem_inter.mp hx
    obtain ⟨y,hy,xy⟩ := mem_neighbors.mp x2
    exact h.1 x1 hy xy
  exact ⟨h,by rw [e]; simp⟩

noncomputable def endpoints (I J : Finset V) (A : Finset (Desc G)) : Finset (Desc G) := by
  classical
  exact insert (.bank I) (insert (.bank J) A)

def Answer (o : Oracle G) (p q : ℕ) (I J : Finset V) (A : Finset (Desc G)) : Prop :=
  Walk o p q (endpoints I J A) (.bank I) (.bank J)

theorem guarantee (o : Oracle G) (pp : 4*q ≤ p) (d : Deck G p q A) (I J : Finset V) :
    (TAR G p I J → Answer o p q I J A) ∧
    (Answer o p q I J A → TAR G (p-4*q) I J) := by
  classical
  refine ⟨fun h => ?_,fun g => Walk.sound g⟩
  have d' : Deck G p q (endpoints I J A) := by
    intro U i a b
    obtain ⟨z,hz,c⟩ := d U i a b
    exact ⟨z,by simp [endpoints,hz],c⟩
  obtain ⟨hi,hj⟩ := h.ends
  obtain ⟨S,si,cs⟩ := exists_subset_card_eq hi.2
  obtain ⟨T,tj,ct⟩ := exists_subset_card_eq hj.2
  exact Walk.lift o d' pp h (by simp [endpoints]) (by simp [endpoints])
    hi.1 hj.1 (hi.bank q) (hj.bank q) si tj si tj cs ct

end MaxMin

