import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic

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

/-
For every length and any H, a fixed polynomial gives aligned blocks
whose full prime-power factors q satisfy q^H ≤ n. At primorial inputs
the desired valuation inequality holds up to a positive multiple of log n
and for n < p^H. The construction adapts Balog and Wooley, On strings
of consecutive integers with no large prime factors (1998). Each large
prime occurs in just one cyclotomic factor, which bounds its entire power.
-/

namespace SmoothBlocks

open Finset Polynomial

lemma value_pos {z : ℕ} (hz : 1 < z) (d : ℕ) :
    0 < ((cyclotomic d ℤ).eval (z : ℤ)).natAbs := by
  apply Int.natAbs_pos.mpr
  exact (cyclotomic_pos' d (show (1 : ℤ) < z by exact_mod_cast hz)).ne'

lemma values_product {z D : ℕ} (hz : 1 < z) (hD : 0 < D) :
    ∏ d ∈ D.divisors, ((cyclotomic d ℤ).eval (z : ℤ)).natAbs = z ^ D - 1 := by
  have h := congrArg (eval (z : ℤ)) (prod_cyclotomic_eq_X_pow_sub_one hD ℤ)
  simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] at h
  have habs := congrArg Int.natAbsHom h
  have hpos : 1 ≤ z ^ D := Nat.one_le_pow _ _ (by omega)
  simpa only [map_prod, Int.natAbsHom_apply, ← Int.natCast_pow, ← Int.natCast_one,
    ← Int.natCast_sub hpos, Int.natAbs_natCast] using habs

lemma index_of_prime {p D z d : ℕ} (hp : p.Prime) (hlarge : D < p)
    (hm : d ∈ D.divisors) (h : p ∣ ((cyclotomic d ℤ).eval (z : ℤ)).natAbs) :
    d = orderOf (z : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  have hDpos := (Nat.mem_divisors.mp hm).2
  have hdpos := Nat.pos_of_mem_divisors hm
  have hdle := Nat.le_of_dvd (Nat.pos_of_ne_zero hDpos) (Nat.dvd_of_mem_divisors hm)
  let : NeZero (d : ZMod p) := ⟨by
    intro zero
    have hdiv := (ZMod.natCast_eq_zero_iff d p).mp zero
    have := Nat.le_of_dvd hdpos hdiv
    omega⟩
  have hint : (p : ℤ) ∣ (cyclotomic d ℤ).eval (z : ℤ) :=
    Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using h)
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hint
  have heval := cyclotomic.eval_apply (z : ℤ) d (Int.castRingHom (ZMod p))
  have hroot : (cyclotomic d (ZMod p)).IsRoot (z : ZMod p) := by
    simpa using heval.trans zero
  exact (isRoot_cyclotomic_iff.mp hroot).eq_orderOf

lemma value_upper {z : ℕ} (hz : 1 < z) (d : ℕ) :
    ((cyclotomic d ℤ).eval (z : ℤ)).natAbs ≤ (z + 1) ^ d.totient := by
  have hz' : (1 : ℝ) < z := by exact_mod_cast hz
  have hc := cyclotomic.eval_apply (z : ℤ) d (algebraMap ℤ ℝ)
  have hpos := cyclotomic_pos' d (show (1 : ℤ) < z by exact_mod_cast hz)
  have hreal : (((cyclotomic d ℤ).eval (z : ℤ)).natAbs : ℝ) = (cyclotomic d ℝ).eval (z : ℝ) := by
    rw [Nat.cast_natAbs, abs_of_nonneg (by exact_mod_cast hpos.le)]
    simpa using hc.symm
  have h := hreal.le.trans (cyclotomic_eval_le_add_one_pow_totient hz' d)
  exact_mod_cast h

/-- Every exact p-primary factor is bounded by the size of a single
cyclotomic polynomial of degree at most phi(D). -/
lemma prime_power_bound {p z D : ℕ} (hp : p.Prime) (hz : 1 < z) (hD : 0 < D)
    (hlarge : D < p) : p ^ padicValNat p (z ^ D - 1) ≤ (z + 1) ^ D.totient := by
  let : Fact p.Prime := ⟨hp⟩
  let F (i : ℕ) := ((cyclotomic i ℤ).eval (z : ℤ)).natAbs
  by_cases hd : p ∣ z ^ D - 1
  swap
  · rw [padicValNat.eq_zero_of_not_dvd hd, pow_zero]
    exact Nat.one_le_pow _ _ (by omega)
  rw [← values_product hz hD] at hd
  change p ∣ ∏ j ∈ D.divisors, F j at hd
  obtain ⟨d, hm, hpd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  have alone : ¬ p ∣ ∏ j ∈ D.divisors.erase d, F j := by
    intro hr
    obtain ⟨j, hj, hpj⟩ := (hp.prime.dvd_finsetProd_iff _).mp hr
    obtain ⟨hne, hin⟩ := mem_erase.mp hj
    exact hne ((index_of_prime hp hlarge hin hpj).trans (index_of_prime hp hlarge hm hpd).symm)
  have rest : (∏ j ∈ D.divisors.erase d, F j) ≠ 0 := by
    intro h
    exact alone (h.symm ▸ dvd_zero p)
  have eqval : padicValNat p (z ^ D - 1) = padicValNat p (F d) := by
    rw [← values_product hz hD]
    change padicValNat p (∏ j ∈ D.divisors, F j) = padicValNat p (F d)
    rw [← mul_prod_erase D.divisors F hm,
      padicValNat.mul (value_pos hz d).ne' rest, padicValNat.eq_zero_of_not_dvd alone, Nat.add_zero]
  rw [eqval]
  have hexp := Nat.le_of_dvd (Nat.totient_pos.mpr hD) (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hm))
  exact (Nat.le_of_dvd (value_pos hz d) pow_padicValNat_dvd).trans
    ((value_upper hz d).trans (Nat.pow_le_pow_right (by omega) hexp))

/-- Finite sets of primes beyond any fixed cutoff have arbitrarily large
reciprocal sums. -/
lemma large_prime_sum (M H : ℕ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ M < p) ∧ (H : ℝ) < ∑ p ∈ s, (1 : ℝ) / p := by
  classical
  let f : ℕ → ℝ := fun p => if p.Prime then 1 / p else 0
  have nonneg : 0 ≤ f := by intro p; dsimp [f]; split <;> positivity
  have diverges : ¬ Summable f := by
    intro h
    apply Nat.Primes.not_summable_one_div
    exact (Nat.Primes.summable_iff_summable_ite (fun n : ℕ => (1 : ℝ) / n)).mpr h
  let a := range (M + 1)
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, (H : ℝ) + ∑ p ∈ a, f p < ∑ p ∈ s, f p := by
    by_contra! bound
    exact diverges (summable_of_sum_le nonneg bound)
  let t := (s \ a).filter Nat.Prime
  refine ⟨t, ?_, ?_⟩
  · intro p hp
    obtain ⟨hsa, hprime⟩ := mem_filter.mp hp
    have hlow := (mem_sdiff.mp hsa).2
    exact ⟨hprime, by simpa [a, Nat.succ_le_iff] using hlow⟩
  · have hlow := sum_le_sum_of_subset_of_nonneg (inter_subset_right : s ∩ a ⊆ a)
        (fun p _ _ => nonneg p)
    have split : (∑ p ∈ s ∩ a, f p) + ∑ p ∈ s \ a, f p = ∑ p ∈ s, f p :=
      sum_inter_add_sum_sdiff s a f
    have same : (∑ p ∈ t, (1 : ℝ) / p) = ∑ p ∈ s \ a, f p := by
      simp only [t, sum_filter, f]
    rw [same]
    linarith

/-- An exponent with small relative totient and coprime to a prescribed
product of previously chosen exponents. -/
lemma sparse_exponent (M H : ℕ) (hM : 0 < M) :
    ∃ D : ℕ, 0 < D ∧ M.Coprime D ∧ H * D.totient < D := by
  classical
  obtain ⟨s, hpr, hsum⟩ := large_prime_sum M H
  let L := ∏ p ∈ s, p
  let D := L * L
  have hL : 0 < L := prod_pos fun p hp => (hpr p hp).1.pos
  have hD : 0 < D := Nat.mul_pos hL hL
  have cop : M.Coprime L := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    apply ((hpr p hp).1.coprime_iff_not_dvd.mpr ?_).symm
    intro dvd
    exact (hpr p hp).2.not_ge (Nat.le_of_dvd hM dvd)
  refine ⟨D, hD, cop.mul_right cop, ?_⟩
  have pdL (p : ℕ) (hp : p ∈ s) : p ∣ L := dvd_prod_of_mem (fun q : ℕ => q) hp
  have pdD (p : ℕ) (hp : p ∈ s) : p ∣ D := (pdL p hp).trans (dvd_mul_right L L)
  have contribution (p : ℕ) (hp : p ∈ s) :
      (1 / (p : ℝ)) * D.totient = ((D / p).totient : ℝ) := by
    obtain ⟨v, hv⟩ := pdL p hp
    have hppos := (hpr p hp).1.pos
    have hprod : D = p * (v * L) := calc
      D = (p * v) * L := congrArg (fun x => x * L) hv
      _ = _ := Nat.mul_assoc _ _ _
    have hquot : D / p = v * L := by rw [hprod, Nat.mul_div_cancel_left _ hppos]
    have hdvd : p ∣ v * L := dvd_mul_of_dvd_right (pdL p hp) _
    have hm : D.totient = p * (D / p).totient := by
      rw [hquot, hprod, Nat.totient_mul_of_prime_of_dvd (hpr p hp).1 hdvd]
    have hreal : (D.totient : ℝ) = p * ((D / p).totient : ℝ) := by exact_mod_cast hm
    have hn : (p : ℝ) ≠ 0 := by exact_mod_cast hppos.ne'
    rw [hreal]
    field_simp
  have sub : s ⊆ D.divisors := fun p hp => Nat.mem_divisors.mpr ⟨pdD p hp, hD.ne'⟩
  have bound : (∑ p ∈ s, (D / p).totient) ≤ D := calc
    _ ≤ ∑ p ∈ D.divisors, (D / p).totient := sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
    _ = D := by rw [Nat.sum_div_divisors, Nat.sum_totient]
  have hposReal : 0 < (D.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hD
  have hlt := mul_lt_mul_of_pos_right hsum hposReal
  rw [sum_mul] at hlt
  have eqsum := sum_congr (s₁ := s) (s₂ := s) rfl contribution
  rw [eqsum] at hlt
  have boundReal : (∑ p ∈ s, ((D / p).totient : ℝ)) ≤ D := by exact_mod_cast bound
  exact_mod_cast hlt.trans_le boundReal

lemma successor_multiple {D d : ℕ} (hD : 0 < D) (hd : 0 < d) (cop : D.Coprime d) :
    ∃ a b : ℕ, 1 + D * a = d * b := by
  let r := Nat.chineseRemainder cop 1 0
  let v := r.val + D * d
  have hv : 0 < v := by
    have := Nat.mul_pos hD hd
    dsimp [v]
    omega
  have modD : Nat.ModEq D 1 v := by
    have h := r.property.1.add (dvd_mul_right D d).modEq_zero_nat
    simpa only [Nat.add_zero] using h.symm
  have dd : d ∣ v := dvd_add (Nat.modEq_zero_iff_dvd.mp r.property.2) (dvd_mul_left d D)
  obtain ⟨a, ha⟩ := (Nat.modEq_iff_dvd' hv).mp modD
  obtain ⟨b, hb⟩ := dd
  exact ⟨a, b, by omega⟩

lemma extend_family {C j D d : ℕ} (hC : 0 < C) (hj : 0 < j) (hD : 0 < D) (hd : 0 < d)
    (cop : D.Coprime d) :
    ∃ L z : ℕ, 0 < L ∧ 0 < z ∧ C * L ^ D = j * z ^ d := by
  obtain ⟨a, b, hab⟩ := successor_multiple hD hd cop
  obtain ⟨c, g, hcg⟩ := successor_multiple hd hD cop.symm
  refine ⟨C ^ a * j ^ g, C ^ b * j ^ c,
    Nat.mul_pos (pow_pos hC _) (pow_pos hj _), Nat.mul_pos (pow_pos hC _) (pow_pos hj _), ?_⟩
  calc
    C * (C ^ a * j ^ g) ^ D = C ^ (1 + D * a) * j ^ (D * g) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_one,
        Nat.mul_comm a D, Nat.mul_comm g D, Nat.mul_assoc]
    _ = C ^ (d * b) * j ^ (1 + d * c) := by rw [hab, hcg]
    _ = j * (C ^ b * j ^ c) ^ d := by
      rw [mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_one, Nat.mul_comm b d, Nat.mul_comm c d]
      ring

/-- A fixed coefficient C and overall degree D make each shifted form a
difference of powers with a small relative cyclotomic degree. -/
lemma polynomial_family (t H M : ℕ) (hM : 0 < M) :
    ∃ C D : ℕ, 0 < C ∧ 0 < D ∧ M ∣ C ∧
      ∀ j : ℕ, 0 < j → j ≤ t → ∃ d z : ℕ,
        0 < d ∧ 0 < z ∧ d ∣ D ∧ H * d.totient < d ∧ C = j * z ^ d := by
  induction t with
  | zero => exact ⟨M, 1, hM, by decide, dvd_refl _, by intros; omega⟩
  | succ t ih =>
    obtain ⟨C, D, hC, hD, hMC, previous⟩ := ih
    obtain ⟨d, hd, cop, hthin⟩ := sparse_exponent D H hD
    obtain ⟨L, z, hL, hz, hnew⟩ := extend_family hC (Nat.succ_pos t) hD hd cop
    refine ⟨C * L ^ D, D * d, Nat.mul_pos hC (pow_pos hL _), Nat.mul_pos hD hd,
      hMC.trans (dvd_mul_right _ _), ?_⟩
    intro j hj ht
    rcases eq_or_lt_of_le ht with rfl | hprev
    · exact ⟨d, z, hd, hz, dvd_mul_left _ _, hthin, hnew⟩
    · obtain ⟨b, u, hb, hu, hbd, hsmall, hfactor⟩ := previous j hj (by omega)
      obtain ⟨v, hv⟩ := hbd
      refine ⟨b, u * L ^ v, hb, Nat.mul_pos hu (pow_pos hL _),
        (show b ∣ D from ⟨v, hv⟩).trans (dvd_mul_right _ _), hsmall, ?_⟩
      rw [hfactor, hv, mul_pow, ← pow_mul, Nat.mul_comm v b, Nat.mul_assoc]

lemma aligned_factor {N j p : ℕ} (hp : p.Prime) (hj : 0 < j) (hN : 0 < N)
    (halign : j * p ∣ N) : padicValNat p (N - j) = padicValNat p j := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨w, hw⟩ := halign
  have hwpos : 0 < w := by
    by_contra! h
    have : w = 0 := by omega
    simp [this] at hw
    omega
  have hpwm : p ≤ p * w := by simpa using (Nat.mul_le_mul_left p hwpos)
  have hdiff : p * w - (p * w - 1) = 1 := by have := hp.two_le; omega
  have notdiv : ¬ p ∣ p * w - 1 := by
    intro h
    have hh := Nat.dvd_sub (dvd_mul_right p w) h
    rw [hdiff] at hh
    exact hp.not_dvd_one hh
  have fac : N - j = j * (p * w - 1) := by rw [hw, Nat.mul_sub, Nat.mul_one, Nat.mul_assoc]
  rw [fac, padicValNat.mul hj.ne' (by have := hp.two_le; omega),
    padicValNat.eq_zero_of_not_dvd notdiv, Nat.add_zero]

lemma degree_gap {z a d : ℕ} (hz : 0 < z) (ha : a < d) (hlarge : 2 ^ a < z) :
    (z + 1) ^ a < z ^ d := calc
  _ ≤ (2 * z) ^ a := Nat.pow_le_pow_left (by omega) _
  _ = 2 ^ a * z ^ a := mul_pow _ _ _
  _ < z * z ^ a := Nat.mul_lt_mul_of_pos_right hlarge (pow_pos hz a)
  _ = z ^ (a + 1) := (pow_succ' _ _).symm
  _ ≤ z ^ d := Nat.pow_le_pow_right hz ha

/-- A fixed polynomial gives a power-smooth block at every positive input. -/
lemma smooth_polynomial_family (t H M : ℕ) (hM : 0 < M) :
    ∃ C D : ℕ, 0 < C ∧ 0 < D ∧ M ∣ C ∧
      ∀ y : ℕ, 0 < y → t < C * y ^ D ∧
        ∀ j : ℕ, 0 < j → j ≤ t → ∀ p : ℕ, p.Prime →
          (p ^ padicValNat p (C * y ^ D - j)) ^ H < C * y ^ D := by
  obtain ⟨C, D, hC, hD, hMC, family⟩ := polynomial_family t H M hM
  let K := max t D
  let A := K.factorial
  let base := max t (max (t ^ H) (2 ^ D)) + 4
  let scale := base * (A * A)
  have hA : 0 < A := Nat.factorial_pos _
  have hb : 0 < base := by dsimp [base]; omega
  have hscale : 0 < scale := Nat.mul_pos hb (Nat.mul_pos hA hA)
  refine ⟨C * scale ^ D, D, Nat.mul_pos hC (pow_pos hscale D), hD,
    hMC.trans (dvd_mul_right _ _), ?_⟩
  intro y hy
  let Y := scale * y
  let N := C * Y ^ D
  have rep : N = C * scale ^ D * y ^ D := by dsimp [N, Y]; rw [mul_pow, Nat.mul_assoc]
  rw [← rep]
  have hbaseY : base ≤ Y := calc
    base ≤ scale := by simpa only [Nat.mul_one] using (Nat.mul_le_mul_left base (Nat.mul_pos hA hA))
    _ ≤ Y := by simpa only [Nat.mul_one] using (Nat.mul_le_mul_left scale hy)
  have pastT : t + 4 ≤ base := Nat.add_le_add_right (le_max_left _ _) 4
  have pastPower : t ^ H + 4 ≤ base := Nat.add_le_add_right
    ((le_max_left (t ^ H) (2 ^ D)).trans (le_max_right _ _)) 4
  have pastTwo : 2 ^ D + 4 ≤ base := Nat.add_le_add_right
    ((le_max_right (t ^ H) (2 ^ D)).trans (le_max_right _ _)) 4
  have hY : 0 < Y := hb.trans_le hbaseY
  have hYN : Y ≤ N := calc
    Y ≤ Y ^ D := by simpa only [pow_one] using (Nat.pow_le_pow_right hY hD : Y ^ 1 ≤ Y ^ D)
    _ ≤ N := by simpa only [Nat.one_mul] using (Nat.mul_le_mul_right (Y ^ D) hC)
  have hN : 0 < N := hY.trans_le hYN
  have hAY : A * A ∣ Y := (dvd_mul_left (A * A) base).trans (dvd_mul_right scale y)
  have hYNdiv : Y ∣ N := (dvd_pow_self Y hD.ne').trans (dvd_mul_left _ _)
  refine ⟨by omega, ?_⟩
  intro j hj hjt p hp
  let : Fact p.Prime := ⟨hp⟩
  by_cases small : p ≤ K
  · have halign : j * p ∣ N :=
      (Nat.mul_dvd_mul (Nat.dvd_factorial hj (hjt.trans (le_max_left _ _)))
        (Nat.dvd_factorial hp.pos small)).trans (hAY.trans hYNdiv)
    rw [aligned_factor hp hj hN halign]
    have hpower : p ^ padicValNat p j ≤ j := Nat.le_of_dvd hj pow_padicValNat_dvd
    exact (Nat.pow_le_pow_left (hpower.trans hjt) H).trans_lt (by omega)
  · obtain ⟨d, z, hd, hz, hdD, hthin, hfactor⟩ := family j hj hjt
    have hdle := Nat.le_of_dvd hD hdD
    obtain ⟨v, hv⟩ := hdD
    have hvpos : 0 < v := by
      by_contra! h
      have : v = 0 := by omega
      simp [this] at hv
      omega
    let Z := z * Y ^ v
    have hYZ : Y ≤ Z := calc
      Y ≤ Y ^ v := by simpa only [pow_one] using (Nat.pow_le_pow_right hY hvpos : Y ^ 1 ≤ Y ^ v)
      _ ≤ Z := by simpa only [Nat.one_mul] using (Nat.mul_le_mul_right (Y ^ v) hz)
    have hZ : 1 < Z := by omega
    have heq : N = j * Z ^ d := by
      change C * Y ^ D = j * (z * Y ^ v) ^ d
      rw [hfactor, hv, mul_pow z (Y ^ v) d, ← pow_mul Y v d, Nat.mul_comm v d, Nat.mul_assoc]
    have hlarge : D < p := lt_of_le_of_lt (le_max_right _ _) (Nat.lt_of_not_ge small)
    have hnot : ¬ p ∣ j := by
      intro h
      exact (lt_of_le_of_lt (hjt.trans (le_max_left _ _)) (Nat.lt_of_not_ge small)).not_ge
        (Nat.le_of_dvd hj h)
    have hZd : Z ≤ Z ^ d := by
      simpa only [pow_one] using (Nat.pow_le_pow_right hZ.le hd : Z ^ 1 ≤ Z ^ d)
    have hfac : N - j = j * (Z ^ d - 1) := by rw [heq, Nat.mul_sub, Nat.mul_one]
    rw [hfac, padicValNat.mul hj.ne' (by omega), padicValNat.eq_zero_of_not_dvd hnot, Nat.zero_add]
    have bound := Nat.pow_le_pow_left (prime_power_bound hp hZ hd (hdle.trans_lt hlarge)) H
    rw [← pow_mul (Z + 1) d.totient H] at bound
    let a := d.totient * H
    have had : a < d := by simpa only [a, Nat.mul_comm H] using hthin
    have ha2 := Nat.pow_le_pow_right (by decide : 0 < 2) (had.le.trans hdle)
    have gap := degree_gap hZ.le had (show 2 ^ a < Z by omega)
    have hlim : Z ^ d ≤ N := by
      rw [heq]
      simpa only [Nat.one_mul] using (Nat.mul_le_mul_right (Z ^ d) hj)
    have final := (bound.trans_lt gap).trans_le hlim
    omega

lemma factorial_valuation_sum (p t : ℕ) [Fact p.Prime] :
    ∑ i ∈ range t, padicValNat p (i + 1) = padicValNat p t.factorial := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _), add_comm]

/-- One positive constant works for all lower bounds and finite prime cutoffs.
At the selected endpoints the valuation test holds for every prime below a
fixed positive multiple of log n, and for every prime with n < p^H. -/
lemma valuations_outside_logarithmic_window (t H M : ℕ) (hM : 0 < M) :
    ∃ K : ℕ, 0 < K ∧ ∀ B lower : ℕ, ∃ n : ℕ, lower < n ∧ t ≤ n ∧ M ∣ n + 1 ∧
      (∀ j : ℕ, 0 < j → j ≤ t → ∀ p : ℕ, p.Prime →
        (p ^ padicValNat p (n + 1 - j)) ^ H ≤ n) ∧
      ∀ p : ℕ, p.Prime → (p ≤ B ∨ 4 ^ (K * p) ≤ n ∨ n < p ^ H) →
        ∑ i ∈ range t, padicValNat p (n - i) ≤ padicValNat p n.centralBinom := by
  have hf : 0 < t.factorial := Nat.factorial_pos _
  obtain ⟨C, D, hC, hD, hperiod, family⟩ :=
    smooth_polynomial_family t H (M * t.factorial) (Nat.mul_pos hM hf)
  refine ⟨D + 1, Nat.succ_pos _, ?_⟩
  intro B lower
  let L := max (max B lower) C + 3
  let y := primorial L
  let N := C * y ^ D
  let n := N - 1
  have hL : 2 < L := by dsimp [L]; omega
  have low : lower < L := by dsimp [L]; omega
  have cut : B ≤ L := by dsimp [L]; omega
  have coeff : C ≤ L := by dsimp [L]; omega
  have hy : 0 < y := primorial_pos L
  have hLy : L < y := lt_primorial_self hL
  have hyN : y ≤ N := calc
    y ≤ y ^ D := by simpa only [pow_one] using (Nat.pow_le_pow_right hy hD : y ^ 1 ≤ y ^ D)
    _ ≤ N := by simpa only [Nat.one_mul] using (Nat.mul_le_mul_right (y ^ D) hC)
  have hN : 0 < N := hy.trans_le hyN
  have hs : n + 1 = N := Nat.sub_add_cancel hN
  have hnN : n < N := by dsimp [n]; omega
  have hsize : N ≤ 4 ^ ((D + 1) * L) := calc
    N ≤ 4 ^ L * (4 ^ L) ^ D := Nat.mul_le_mul (coeff.trans (hLy.le.trans (primorial_le_four_pow L)))
      (Nat.pow_le_pow_left (primorial_le_four_pow L) D)
    _ = 4 ^ ((D + 1) * L) := by rw [← pow_mul, ← pow_add]; congr 1; ring
  obtain ⟨htN, smooth⟩ := family y hy
  change t < N at htN
  have hfac : t.factorial ∣ C := (dvd_mul_left t.factorial M).trans hperiod
  have facN : t.factorial ∣ n + 1 := by rw [hs]; exact hfac.trans (dvd_mul_right _ _)
  have modN : M ∣ n + 1 := by
    rw [hs]; exact ((dvd_mul_right M t.factorial).trans hperiod).trans (dvd_mul_right _ _)
  have bounds (j : ℕ) (hj : 0 < j) (hjt : j ≤ t) (p : ℕ) (hp : p.Prime) :
      (p ^ padicValNat p (n + 1 - j)) ^ H ≤ n := by
    rw [hs]
    have h := smooth j hj hjt p hp
    change (p ^ padicValNat p (N - j)) ^ H < N at h
    omega
  refine ⟨n, by omega, by omega, modN, bounds, ?_⟩
  intro p hp hcase
  let : Fact p.Prime := ⟨hp⟩
  by_cases small : p ≤ L
  · have hpY : p ∣ y ^ D := (hp.dvd_primorial_iff.mpr small).trans (dvd_pow_self y hD.ne')
    have equal : ∑ i ∈ range t, padicValNat p (n - i) = ∑ i ∈ range t, padicValNat p (i + 1) := by
      apply sum_congr rfl
      intro i hi
      have it := mem_range.mp hi
      have hterm : (i + 1) ∣ C := (Nat.dvd_factorial (Nat.succ_pos i) it).trans hfac
      have halign : (i + 1) * p ∣ n + 1 := by rw [hs]; exact Nat.mul_dvd_mul hterm hpY
      simpa only [Nat.succ_eq_add_one, Nat.add_sub_add_right] using
        aligned_factor hp (Nat.succ_pos i) (Nat.succ_pos n) halign
    rw [equal, factorial_valuation_sum]
    exact (padicValNat_dvd_iff_le_of_ne_one hp.ne_one (Nat.centralBinom_ne_zero _)).mp
      (pow_padicValNat_dvd.trans (facN.trans (Nat.succ_dvd_centralBinom _)))
  · have large : n < p ^ H := by
      rcases hcase with fixed | logarithmic | large
      · exact (small (fixed.trans cut)).elim
      · have hpast := Nat.mul_le_mul_left (D + 1) (Nat.le_of_not_ge small)
        exact ((hnN.trans_le hsize).not_ge
          (logarithmic.trans' (Nat.pow_le_pow_right (by decide : 0 < 4) hpast))).elim
      · exact large
    have zero : ∑ i ∈ range t, padicValNat p (n - i) = 0 := by
      apply sum_eq_zero
      intro i hi
      have bound := bounds (i + 1) (Nat.succ_pos i) (mem_range.mp hi) p hp
      rw [Nat.add_sub_add_right] at bound
      by_contra! positive
      have hpow : p ≤ p ^ padicValNat p (n - i) := by
        simpa only [pow_one] using (Nat.pow_le_pow_right hp.pos
          (show 1 ≤ padicValNat p (n - i) by omega))
      exact large.not_ge ((Nat.pow_le_pow_left hpow H).trans bound)
    rw [zero]
    exact Nat.zero_le _

/-- For any block length, any alignment modulus, and any positive reciprocal
smoothness exponent H, there are arbitrarily large aligned endpoints where
every full prime-power factor in the block has H-th power at most n. -/
lemma aligned_power_smooth_blocks (t H M lower : ℕ) (hM : 0 < M) :
    ∃ n : ℕ, lower < n ∧ t ≤ n ∧ M ∣ n + 1 ∧
      ∀ j : ℕ, 0 < j → j ≤ t → ∀ p : ℕ, p.Prime →
        (p ^ padicValNat p (n + 1 - j)) ^ H ≤ n := by
  obtain ⟨_, _, result⟩ := valuations_outside_logarithmic_window t H M hM
  obtain ⟨n, hn, ht, ha, hs, _⟩ := result 0 lower
  exact ⟨n, hn, ht, ha, hs⟩

/-- At arbitrarily large aligned endpoints, every full prime-power factor is
small and the desired central-binomial inequality holds outside the interval
B < p ≤ n^(1/H). -/
lemma valuations_outside_middle (t H B M lower : ℕ) (hM : 0 < M) :
    ∃ n : ℕ, lower < n ∧ t ≤ n ∧ M ∣ n + 1 ∧
      (∀ j : ℕ, 0 < j → j ≤ t → ∀ p : ℕ, p.Prime →
        (p ^ padicValNat p (n + 1 - j)) ^ H ≤ n) ∧
      ∀ p : ℕ, p.Prime → (p ≤ B ∨ n < p ^ H) →
        ∑ i ∈ range t, padicValNat p (n - i) ≤ padicValNat p n.centralBinom := by
  obtain ⟨_, _, result⟩ := valuations_outside_logarithmic_window t H M hM
  obtain ⟨n, hn, ht, ha, hs, checks⟩ := result B lower
  refine ⟨n, hn, ht, ha, hs, ?_⟩
  intro p hp h
  exact checks p hp (h.imp_right Or.inr)

end SmoothBlocks

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3_H3_R2
