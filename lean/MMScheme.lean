import MMSize

/-! Uniform finite search guarantee and multiplicative bound. -/
namespace MaxMin
open Finset
variable {V N : Type} [DecidableEq V] [Fintype V] [Fintype N] [PartialOrder N]
variable {G : SimpleGraph V} {r p q s t : ℕ}

structure Checked (o : Oracle G) (r p q t : ℕ) (D : Finset (Desc G)) : Prop where
  listBound : D.card ≤ 2^budget r t (2*r)
  bridgeBound : ∀ I J, ∀ a ∈ endpoints I J D, ∀ b ∈ endpoints I J D,
    (traces (a.wall ∪ b.wall) p).card ≤ 2^((4*coeff r+8)*t)
  complete : ∀ I J, TAR G p I J → Answer o p q I J D
  sound : ∀ I J, Answer o p q I J D → TAR G (p-4*q) I J

theorem certified (o : Oracle G) (π : Policy G r p q t)
    (pos : 0 < p) (tw : 0 < t) (bound : p < r*(q+1)) (cut : 4*q ≤ p) :
    Checked o r p q t (explore o π (2*r) ∅ ∅) := by
  have g := explore_size o π (Y:=∅) (A:=∅) (b:=2*r) pos tw bound (by simp)
  have d := full_deck o π bound
  refine ⟨g.1,?_,fun I J => (guarantee o cut d I J).1, fun I J => (guarantee o cut d I J).2⟩
  intro I J a ha b hb
  exact wall_pair pos (endpoint_size g.2 a ha) (endpoint_size g.2 b hb)

/-- For every positive target, a fixed list is sufficient simultaneously
for all choices of initial and final states. -/
theorem Rooted.scheme (T : Rooted G N t) (o : Oracle G) (pos : 0 < p)
    (tw : 0 < t) (s : ℕ) :
    let r := 4*(s+1)
    let q := p/r
    ∃ π : Policy G r p q t,
      Checked o r p q t (explore o π (2*r) ∅ ∅) ∧ p*s ≤ (p-4*q)*(s+1) := by
  let r := 4*(s+1)
  let q := p/r
  have bound : p < r*(q+1) := Nat.lt_mul_div_succ p (show 0 < r by unfold r; omega)
  have loss : 4*q*(s+1) ≤ p := by
    rw [mul_right_comm]
    exact Nat.mul_div_le p r
  obtain ⟨π⟩ := T.layout.policy pos bound
  have cut : 4*q ≤ p := (Nat.le_mul_of_pos_right _ (Nat.succ_pos s)).trans loss
  refine ⟨π,certified o π pos tw bound cut,?_⟩
  change p*s ≤ (p-4*q)*(s+1)
  rw [Nat.sub_mul,Nat.mul_add p s]
  omega

theorem largest {I J : Finset V} (s : ℕ)
    (D : ℕ → Finset (Desc G)) (o : Oracle G)
    (ok : ∀ p, 0 < p → p ≤ min I.card J.card →
      Checked o (4*(s+1)) p (p/(4*(s+1))) t (D p))
    (val : ℕ) (feasible : TAR G val I J)
    (p : ℕ) (upper : p ≤ min I.card J.card)
    (accept : p = 0 ∨ Answer o p (p/(4*(s+1))) I J (D p))
    (maximal : ∀ a, 0 < a → a ≤ min I.card J.card →
      Answer o a (a/(4*(s+1))) I J (D a) → a ≤ p) :
    TAR G (p-4*(p/(4*(s+1)))) I J ∧ val*s ≤ (p-4*(p/(4*(s+1))))*(s+1) := by
  have vp : val ≤ p := by
    by_cases v : val = 0
    · omega
    have l := le_min feasible.ends.1.2 feasible.ends.2.2
    exact maximal val (by omega) l ((ok val (by omega) l).complete I J feasible)
  by_cases z : p = 0
  · have v : val = 0 := by omega
    subst p; subst val; simpa using feasible
  have loss : 4*(p/(4*(s+1)))*(s+1) ≤ p := by
    rw [mul_right_comm]
    exact Nat.mul_div_le p (4*(s+1))
  refine ⟨(ok p (by omega) upper).sound I J (accept.resolve_left z),?_⟩
  rw [Nat.sub_mul,Nat.mul_add p s]
  have := Nat.mul_le_mul_right s vp
  omega

end MaxMin

