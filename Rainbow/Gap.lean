import Rainbow.FourCuts
import Rainbow.Obstacles

/-! Spanning pairs. The weaker member is a book with four leaves. -/
namespace Rainbow.Graph.Example
open Finset Filter

theorem cut_order (t : ℕ) (ht : 1 ≤ t) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Universal (X t) (H t) k n} N ∧
        cubeScale k / L < N ∧ (N:ℝ) ≤ 12289*cubeScale k := by
  obtain ⟨L,pos,hit⟩ := branches_order (t+2) (8+t) (by omega)
  exact ⟨L,pos,hit.mono fun _ h =>
    h ℕ _ _ (cut_sym t) (cut_loop t) (size t).le (cut_branches t)⟩

/-- Integer polynomial gap between least thresholds. -/
theorem power_gap (t : ℕ) (ht : 1 ≤ t) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∃ A B : ℕ,
      IsLeast {n | Universal (X t) (H t) k n} A ∧
      IsLeast {n | Universal (X t) (G t) k n} B ∧ k * B^3 < C * A^3 := by
  obtain ⟨L,pos,hit⟩ := cut_order t ht
  obtain ⟨_,_,lin⟩ := linear t
  refine ⟨(2*L)^3,by positivity,?_⟩
  filter_upwards [hit,lin,eventually_ge_atTop 1] with k a b hk
  obtain ⟨A,ma,low,_⟩ := a
  obtain ⟨B,mb,_,up⟩ := b
  refine ⟨A,B,ma,mb,?_⟩
  have p := (div_lt_iff₀ (show 0 < (L:ℝ) by positivity)).mp low
  have c : 0 ≤ cubeScale k := Real.rpow_nonneg (by positivity) _
  have d := pow_lt_pow_left₀ p c (by decide : (3:ℕ) ≠ 0)
  rw [cubeScale_pow,mul_pow] at d
  have e : k^4 < A^3*L^3 := by exact_mod_cast d
  calc
    _ ≤ k * (2*k)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 8*k^4 := by ring
    _ < 8*(A^3*L^3) := Nat.mul_lt_mul_of_pos_left e (by decide)
    _ = _ := by ring

theorem separation (t : ℕ) (ht : 1 ≤ t) (M : ℝ) (_hM : 0 ≤ M) :
    ∀ᶠ k : ℕ in atTop, ∃ A B : ℕ,
      IsLeast {n | Universal (X t) (H t) k n} A ∧
      IsLeast {n | Universal (X t) (G t) k n} B ∧ M*B < A := by
  obtain ⟨C,pos,gap⟩ := power_gap t ht
  filter_upwards [gap,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((C:ℝ)*M^3))] with k pair big
  obtain ⟨A,B,ma,mb,lt⟩ := pair
  refine ⟨A,B,ma,mb,?_⟩
  by_contra! small
  have le : (C:ℝ)*A^3 ≤ k*(B:ℝ)^3 := by
    calc
      _ ≤ C*(M*B)^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) small _)
        (by positivity)
      _ = C*M^3*B^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right big (by positivity)
  exact not_le_of_gt lt (by exact_mod_cast le)

end Rainbow.Graph.Example
