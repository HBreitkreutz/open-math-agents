import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3

/-!
For Erdős 396, earlier reductions compare Kummer carries of the stripped
cofactor and align endpoints at small primes (including PR 55198).
Here the large-prime condition only tests moduli up to the square of the
exact prime power in a block entry. The small-prime condition specifies
the least exponent that suffices uniformly in the residue class of minus one.
-/

-- Credit: @HBreitkreutz

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3_H3_R2

open Finset

/-- For large primes the tests use only the first a digits of the cofactor
after removing its exact prime power. For small primes the exponent in the
alignment condition depends only on the length of the block. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      p ^ max (Nat.log p (k + 1) + 1) (padicValNat p (k + 1).factorial) ∣ n + 1) ∧
    ∀ i ≤ k, ∀ p : ℕ, p.Prime → k + 1 < p → ∀ a u : ℕ, 0 < a →
      n - i = p ^ a * u → ¬ p ∣ u →
      ∀ s : ℕ, 0 < s → s ≤ a → p ^ s ≤ 2 * (u % p ^ s)

/-- Exactly which powers of p make the residue class of -1 work uniformly
for this prime and block length. -/
def H2 : Prop :=
  ∀ k p e : ℕ, p.Prime →
    ((∀ n : ℕ, k < n → p ^ e ∣ n + 1 →
      ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ padicValNat p n.centralBinom) ↔
      k + 1 < p ^ e ∧ padicValNat p (k + 1).factorial ≤ e)

lemma central_carry_count (n p b : ℕ) (hp : p.Prime) (hb : Nat.log p (2 * n) < b) :
    padicValNat p n.centralBinom =
      ((Ico 1 b).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  let : Fact p.Prime := ⟨hp⟩
  simpa only [Nat.centralBinom, two_mul] using padicValNat_choose' (p := p) (n := n) (k := n) (b := b)
    (by simpa only [two_mul] using hb)

lemma valuation_eq_floor_sum (n p b : ℕ) (hp : p.Prime) (hb : Nat.log p (2 * n) < b) :
    padicValNat p n.centralBinom =
      ∑ j ∈ Ico 1 b, ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
  rw [central_carry_count n p b hp hb]
  simp only [two_mul, Nat.add_div (pow_pos hp.pos _), Nat.add_sub_cancel_left, sum_boole,
    Nat.cast_id]

lemma scaled_remainder (A u D i : ℕ) (hD : 0 < D) (hi : i < A) :
    (A * u + i) % (A * D) = A * (u % D) + i := by
  have hr := Nat.mod_lt u hD
  have hlt : A * (u % D) + i < A * D := calc
    _ < A * (u % D) + A := Nat.add_lt_add_left hi _
    _ = A * (u % D + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ A * D := Nat.mul_le_mul_left _ hr
  have heq : A * u + i = (A * D) * (u / D) + (A * (u % D) + i) := by
    conv_lhs => arg 1; arg 2; rw [← Nat.mod_add_div u D]
    ring
  rw [heq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Appending the low digit block i gives carries at positions a+1 through
2a when all the listed residues of u occupy the upper half. -/
lemma cofactor_carries {p a u i n : ℕ} (hp : p.Prime) (hi : i < p ^ a)
    (hn : n = p ^ a * u + i)
    (high : ∀ s : ℕ, 0 < s → s ≤ a → p ^ s ≤ 2 * (u % p ^ s)) :
    a ≤ padicValNat p n.centralBinom := by
  let b := 2 * n + 2 * a + 1
  have hb : Nat.log p (2 * n) < b := by
    have := Nat.log_le_self p (2 * n)
    dsimp [b]
    omega
  rw [central_carry_count n p b hp hb]
  calc
    a = (Ico (a + 1) (2 * a + 1)).card := by rw [Nat.card_Ico]; omega
    _ ≤ _ := by
      apply card_le_card
      intro j hj
      obtain ⟨hlo, hhi⟩ := mem_Ico.mp hj
      apply mem_filter.mpr
      refine ⟨mem_Ico.mpr ⟨by omega, by dsimp [b]; omega⟩, ?_⟩
      let s := j - a
      have hs : 0 < s := by dsimp [s]; omega
      have hsa : s ≤ a := by dsimp [s]; omega
      have hjs : j = a + s := by dsimp [s]; omega
      rw [hjs, pow_add, hn, scaled_remainder _ _ _ _ (pow_pos hp.pos s) hi]
      have h := Nat.mul_le_mul_left (p ^ a) (high s hs hsa)
      nlinarith only [h, Nat.zero_le i]

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3.H3 := by
  intro witnesses localCriterion _ _ boundSum _ k
  obtain ⟨n, hkn, smallPrimes, largePrimes⟩ := witnesses k
  refine ⟨n, hkn, ?_⟩
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  rw [← valuation_eq_floor_sum n p _ hp (Nat.lt_succ_of_le (Nat.log_le_self _ _))]
  by_cases small : p ≤ k + 1
  · let e := max (Nat.log p (k + 1) + 1) (padicValNat p (k + 1).factorial)
    have he : k + 1 < p ^ e := Nat.lt_pow_of_log_lt hp.one_lt
      (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
    exact (localCriterion k p e hp).mpr ⟨he, le_max_right _ _⟩ n hkn (smallPrimes p hp small)
  · have big : k + 1 < p := by omega
    apply boundSum k n p _ hp hkn big
    intro i hi
    let a := padicValNat p (n - i)
    change a ≤ _
    rcases Nat.eq_zero_or_pos a with ha | ha
    · omega
    obtain ⟨u, hu⟩ : p ^ a ∣ n - i := pow_padicValNat_dvd
    have hunit : ¬ p ∣ u := by
      intro h
      apply pow_succ_padicValNat_not_dvd (p := p) (n := n - i) (by omega)
      change p ^ (a + 1) ∣ n - i
      rw [hu, pow_succ]
      exact Nat.mul_dvd_mul_left _ h
    have hpa : p ≤ p ^ a := by
      simpa only [pow_one] using (Nat.pow_le_pow_right hp.pos ha : p ^ 1 ≤ p ^ a)
    apply cofactor_carries hp (lt_of_lt_of_le (by omega : i < p) hpa)
      (show n = p ^ a * u + i by rw [← hu]; omega)
    exact largePrimes i hi p hp big a u ha hu hunit

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3_H3_R2

