import Rainbow.Stages
import Rainbow.Gap

/-! One fixed transition in the four-edge path has a polynomial
threshold jump along arbitrarily large colour counts. -/
namespace Rainbow.Graph.Example
open Finset Filter

private lemma middle {t k A : ℕ} (u : Universal (X t) (H t) k A) (i : ℕ) :
    ∃ N : ℕ, IsLeast {n | Universal (X t) (stage t i) k n} N := by
  classical
  have top : Universal (X t) (stage t i) k A := by
    intro n hn w hw
    obtain ⟨c,s,m,no⟩ := u n hn w hw
    refine ⟨c,s,m,?_⟩
    rintro ⟨g,inj,rain⟩
    exact no ⟨g,inj,fun x hx y hy e a ha b hb d =>
      rain x hx y hy (Or.inl e) a ha b hb (Or.inl d)⟩
  have ex : ∃ N : ℕ, Universal (X t) (stage t i) k N := ⟨A,top⟩
  exact ⟨_,Nat.isLeast_find ex⟩

private lemma telescope {C k a b c d e : ℕ} (gap : k*e^3 < C*a^3)
    (p : C*a^12 ≤ k*b^12) (q : C*b^12 ≤ k*c^12)
    (r : C*c^12 ≤ k*d^12) (s : C*d^12 ≤ k*e^12) : False := by
  have bad : (C*a^3)^4 ≤ (k*e^3)^4 := by
    calc
      _ = C^3*(C*a^12) := by ring
      _ ≤ C^3*(k*b^12) := Nat.mul_le_mul_left _ p
      _ = (C^2*k)*(C*b^12) := by ring
      _ ≤ (C^2*k)*(k*c^12) := Nat.mul_le_mul_left _ q
      _ = (C*k^2)*(C*c^12) := by ring
      _ ≤ (C*k^2)*(k*d^12) := Nat.mul_le_mul_left _ r
      _ = k^3*(C*d^12) := by ring
      _ ≤ k^3*(k*e^12) := Nat.mul_le_mul_left _ s
      _ = _ := by ring
  exact not_le_of_gt (pow_lt_pow_left₀ gap (Nat.zero_le _) (by decide : (4:ℕ) ≠ 0)) bad

def Jump (t i C k : ℕ) : Prop :=
  ∃ A B : ℕ, IsLeast {n | Universal (X t) (stage t i) k n} A ∧
    IsLeast {n | Universal (X t) (stage t (i+1)) k n} B ∧ k * B^12 < C * A^12

theorem moving_edge (t : ℕ) (ht : 1 ≤ t) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∃ i < 4, Jump t i C k := by
  obtain ⟨C,pos,gap⟩ := power_gap t ht
  refine ⟨C,pos,?_⟩
  filter_upwards [gap] with k h
  obtain ⟨A,B,ma,mb,lt⟩ := h
  obtain ⟨b,p⟩ := middle ma.1 1
  obtain ⟨c,q⟩ := middle ma.1 2
  obtain ⟨d,r⟩ := middle ma.1 3
  rw [← start t] at ma
  rw [← finish t] at mb
  by_contra! bad
  exact telescope lt
    (le_of_not_gt fun e => bad 0 (by decide) ⟨A,b,ma,p,e⟩)
    (le_of_not_gt fun e => bad 1 (by decide) ⟨b,c,p,q,e⟩)
    (le_of_not_gt fun e => bad 2 (by decide) ⟨c,d,q,r,e⟩)
    (le_of_not_gt fun e => bad 3 (by decide) ⟨d,B,r,mb,e⟩)

/-- The index i is independent of k. There is no claim that the same
index works for every sufficiently large k. -/
theorem fixed_edge (t : ℕ) (ht : 1 ≤ t) :
    ∃ C : ℕ, 0 < C ∧ ∃ i < 4, ∀ K : ℕ, ∃ k ≥ K,
      ∃ A B : ℕ, IsLeast {n | Universal (X t) (stage t i) k n} A ∧
        IsLeast {n | Universal (X t) (stage t (i+1)) k n} B ∧ k * B^12 < C * A^12 := by
  obtain ⟨C,pos,hit⟩ := moving_edge t ht
  refine ⟨C,pos,?_⟩
  change ∃ i < 4, ∀ K : ℕ, ∃ k ≥ K, Jump t i C k
  by_contra! no
  obtain ⟨a,na⟩ := no 0 (by decide)
  obtain ⟨b,nb⟩ := no 1 (by decide)
  obtain ⟨c,nc⟩ := no 2 (by decide)
  obtain ⟨d,nd⟩ := no 3 (by decide)
  obtain ⟨k,⟨i,hi,j⟩,hk⟩ := (hit.and (eventually_ge_atTop (a+b+c+d))).exists
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
  · exact na k (by omega) j
  · exact nb k (by omega) j
  · exact nc k (by omega) j
  · exact nd k (by omega) j

end Rainbow.Graph.Example
