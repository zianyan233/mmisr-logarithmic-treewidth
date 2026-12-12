import MMBase
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Elementary weighted count of sparse traces, without asymptotics or real logs. -/
namespace MaxMin
open Finset

def traces {V : Type} (X : Finset V) (d : ℕ) :=
  X.powerset.filter fun A => A.card ≤ d

theorem mem_traces {V : Type} {X A : Finset V} {d : ℕ} :
    A ∈ traces X d ↔ A ⊆ X ∧ A.card ≤ d := by simp [traces]

theorem all_traces {V : Type} (X : Finset V) (d : ℕ) :
    (traces X d).card ≤ 2^X.card :=
  (card_le_card (filter_subset _ _)).trans (card_powerset X).le

theorem weighted {V : Type} [DecidableEq V] (X : Finset V) (d j : ℕ) (pos : 0 < j) :
    (traces X d).card * j^X.card ≤ j^d * (j+1)^X.card := by
  have e : (j+1)^X.card = ∑ A ∈ X.powerset, j^(X \ A).card := by
    simpa only [prod_const,one_pow,one_mul, Nat.add_comm 1 j]
      using prod_add (fun _ => 1) (fun _ => j) X
  rw [e,mul_sum]
  have sub : traces X d ⊆ X.powerset := filter_subset _ _
  refine le_trans ?_ (sum_le_sum_of_subset (f:=fun A => j^d * j^(X \ A).card) sub)
  rw [← sum_const_nat (s:=traces X d) (f:=fun _ => j^X.card) (m:=j^X.card) (by intros; rfl)]
  apply sum_le_sum
  intro A ha
  obtain ⟨ax,b⟩ := mem_traces.mp ha
  rw [← pow_add,card_sdiff_of_subset ax]
  exact Nat.pow_le_pow_right pos (by omega)

theorem slope (j a : ℕ) (small : a ≤ j) :
    (j-a) * (j+1)^a ≤ j * j^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have s : (j-(a+1)) * (j+1) ≤ (j-a) * j := by
      have e : j-a = (j-(a+1))+1 := by omega
      rw [e,Nat.add_mul,Nat.mul_add]
      omega
    have b := Nat.mul_le_mul_right j (ih (by omega))
    rw [pow_succ,pow_succ,← mul_assoc]
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ s).trans (by simpa only [mul_assoc,mul_comm,mul_left_comm] using b)

theorem dilution (l a b : ℕ) (pos : 0 < l) (fit : b ≤ l*a) :
    (2*l+1)^b ≤ 2^a * (2*l)^b := by
  have step : (2*l+1)^l ≤ 2 * (2*l)^l := by
    have s := slope (2*l) l (by omega)
    rw [show 2*l-l=l by omega] at s
    apply Nat.le_of_mul_le_mul_left _ pos
    exact s.trans (by rw [← mul_assoc, Nat.mul_comm l 2])
  have big := Nat.pow_le_pow_left step a
  rw [← pow_mul,mul_pow,← pow_mul] at big
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (a:=2*l) (n:=l*a-b) (by omega))
  calc
    _ ≤ (2*l+1)^b * (2*l+1)^(l*a-b) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ ≤ _ := by rw [← pow_add,Nat.add_sub_of_le fit,mul_assoc,← pow_add,Nat.add_sub_of_le fit]; exact big

theorem trace_bound {V : Type} [DecidableEq V] (X : Finset V) {d p K t : ℕ}
    (positive : 0 < p) (few : d ≤ 2*p) (bound : X.card*p ≤ K*t*(p+t)) :
    (traces X d).card ≤ 2^((2*K+8)*t) := by
  by_cases hp : t ≤ p
  · apply (all_traces X d).trans
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.le_of_mul_le_mul_right _ positive
    exact bound.trans (by nlinarith [Nat.mul_le_mul_left (K*t) hp])
  let l := t/p + 1
  have pos : 0 < l := Nat.succ_pos _
  have large : t ≤ l*p := by rw [mul_comm]; exact (Nat.lt_mul_div_succ t positive).le
  have small : l*p ≤ 2*t := by
    have := Nat.div_mul_le_self t p
    unfold l
    rw [Nat.add_mul]
    omega
  have fit : X.card ≤ l*(2*K*t) := by
    apply Nat.le_of_mul_le_mul_right _ positive
    apply bound.trans
    have a := Nat.mul_le_mul_left (K*t) (show p+t ≤ 2*(l*p) by omega)
    exact a.trans (by apply le_of_eq; ac_rfl)
  have j : 0 < 2*l := by omega
  have u : (2*l)^d ≤ 2^(8*t) := by
    apply (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=2*l)).le d).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.mul_le_mul_left l few])
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=X.card) j)
  exact (weighted X d (2*l) j).trans ((Nat.mul_le_mul u (dilution l _ _ pos fit)).trans (by
    rw [← mul_assoc,← pow_add]
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_right (by decide)
    nlinarith))

end MaxMin

