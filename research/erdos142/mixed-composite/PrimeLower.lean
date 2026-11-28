import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib

/-!
# A prime-modulus construction for finite arithmetic-progression avoidance

A set of at least p²+1 integers in [1,p(p+1)+1] contains no (p+2)-term
arithmetic progression for every prime p. This formalizes the lower side
of the mixed van der Waerden bounds in Maran–Reddy–Sharma–Tripathi,
https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf .
-/

namespace Erdos142Composite

def holes (p : ℕ) : Finset ℕ :=
  (Finset.Icc 1 p).image (fun j => j * p + 1)

def support (p : ℕ) : Finset ℕ :=
  Finset.Icc 1 (p * (p + 1) + 1) \ holes p

/-- Every progression in the specified interval meets an explicit deletion. -/
theorem hits {p a d : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hd : 0 < d)
    (hlast : a + (p+1)*d ≤ p*(p+1)+1) :
    ∃ i < p+2, a+i*d ∈ holes p := by
  have hp1 := hp.one_lt
  have hdle : d ≤ p := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left (p+1) h
    nlinarith
  by_cases he : d = p
  · subst d
    have ha1 : a = 1 := by nlinarith
    subst a
    refine ⟨1, by omega, Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩⟩
    simp [Nat.add_comm]
  · have hlt : d < p := by omega
    let _ : Fact p.Prime := ⟨hp⟩
    have hd' : (d : ZMod p) ≠ 0 := by
      intro h
      exact (Nat.not_dvd_of_pos_of_lt hd hlt) ((ZMod.natCast_eq_zero_iff d p).mp h)
    let t : ZMod p := (1 - ((a : ZMod p) + d)) / d
    let x : ℕ := a + (t.val+1)*d
    have ht := t.val_lt
    have hz : (x : ZMod p) = (1 : ℕ) := by
      simp only [x, Nat.cast_add, Nat.cast_mul, Nat.cast_one, ZMod.natCast_zmod_val]
      dsimp [t]
      field_simp
      ring
    have hxmod : x % p = 1 := by
      have h := (ZMod.natCast_eq_natCast_iff' x 1 p).mp hz
      rwa [Nat.mod_eq_of_lt hp1] at h
    have hxlo : 1 < x := by
      have h := Nat.mul_le_mul_right d (show 1 ≤ t.val + 1 by omega)
      dsimp [x]
      simp only [one_mul] at h
      omega
    have hxhi : x < p*(p+1)+1 := by
      have h := Nat.mul_le_mul_right d (show t.val+2 ≤ p+1 by omega)
      dsimp [x]
      nlinarith
    have hx := Nat.mod_add_div x p
    rw [hxmod] at hx
    have hjlo : 1 ≤ x/p := by
      cases hq : x/p with
      | zero =>
        rw [hq, Nat.mul_zero, Nat.add_zero] at hx
        omega
      | succ j => exact Nat.succ_pos j
    have hjhi : x/p ≤ p := by
      by_contra! h
      have h' := Nat.mul_le_mul_left p h
      nlinarith
    refine ⟨t.val+1, by omega, Finset.mem_image.mpr ⟨x/p, Finset.mem_Icc.mpr ⟨hjlo,hjhi⟩, ?_⟩⟩
    change x / p * p + 1 = x
    simpa [Nat.mul_comm, Nat.add_comm] using hx

theorem support_subset (p : ℕ) : support p ⊆ Finset.Icc 1 (p*(p+1)+1) :=
  Finset.sdiff_subset

theorem support_free {p : ℕ} (hp : p.Prime) :
    (support p : Set ℕ).IsAPOfLengthFree (p+2 : ℕ) := by
  rintro s hs ⟨a,d,hcard,hset⟩
  exfalso
  have term (i : ℕ) (hi : i < p+2) : a+i*d ∈ support p := by
    apply hs
    rw [hset]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  have h0 : a ∈ support p := by simpa using term 0 (by omega)
  have hlast := term (p+1) (by omega)
  have hd : 0 < d := by
    by_contra! h
    have hzero : d = 0 := by omega
    subst d
    have hsingleton : s = {a} := by
      rw [hset]
      ext x
      constructor
      · rintro ⟨i, _, rfl⟩
        simp
      · intro hx
        have hx' : x = a := hx
        refine ⟨0, ?_, by simp [hx']⟩
        exact_mod_cast (show 0 < p+2 by omega)
    rw [hsingleton] at hcard
    have heq : (1 : ℕ∞) = (p+2 : ℕ) := by simpa using hcard
    have hnat : 1 = p+2 := by exact_mod_cast heq
    omega
  have ha := (Finset.mem_Icc.mp (support_subset p h0)).1
  have hb := (Finset.mem_Icc.mp (support_subset p hlast)).2
  obtain ⟨i, hi, hh⟩ := hits hp ha hd hb
  exact (Finset.mem_sdiff.mp (term i hi)).2 hh

theorem support_card (p : ℕ) : p^2+1 ≤ (support p).card := by
  have hholes : (holes p).card ≤ p := calc
    _ ≤ (Finset.Icc 1 p).card := Finset.card_image_le
    _ = p := by simp
  have h := Finset.le_card_sdiff (holes p) (Finset.Icc 1 (p*(p+1)+1))
  rw [Nat.card_Icc] at h
  change p^2+1 ≤ (Finset.Icc 1 (p*(p+1)+1) \ holes p).card
  have heq : p*(p+1) = p^2+p := by ring
  omega

/-- An unconditional bound on the exact extremal function in Erdős problem 142. -/
theorem lower_bound {p N : ℕ} (hp : p.Prime) (hN : p*(p+1)+1 ≤ N) :
    p^2+1 ≤ Set.IsAPOfLengthFree.maxCard (p+2) N := by
  apply (support_card p).trans
  apply le_csSup
  · refine ⟨(Finset.Icc 1 N).card, ?_⟩
    rintro n ⟨s, hs, _, rfl⟩
    exact Finset.card_le_card hs
  · refine ⟨support p, ?_, support_free hp, rfl⟩
    intro x hx
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp (support_subset p hx)
    exact Finset.mem_Icc.mpr ⟨ha,hb.trans hN⟩

end Erdos142Composite
