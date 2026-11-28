import Mathlib

/-!
# A limitation of fixed differences in the mixed van der Waerden problem

For arbitrarily large primes p with p+2 composite, a deletion set of p+1
points meets every (p+2)-term progression whose difference is at most a
prescribed constant or lies in the upper half of all feasible differences, in the exact interval of Conjecture 4.1.
-/

namespace Erdos142FiniteDifferences

def holes (p : ℕ) : Finset ℕ :=
  insert (p+1) (insert (2*p+2) ((Finset.Icc 2 p).image (fun j => j*p+3)))

lemma first (p : ℕ) : p+1 ∈ holes p := Finset.mem_insert_self _ _

lemma second (p : ℕ) : 2*p+2 ∈ holes p :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

lemma tail {p j : ℕ} (hl : 2 ≤ j) (hu : j ≤ p) : j*p+3 ∈ holes p := by
  apply Finset.mem_insert_of_mem
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hl,hu⟩, rfl⟩

lemma cap {p : ℕ} (hp : 5 ≤ p) : (holes p).card ≤ p+1 := by
  let T := (Finset.Icc 2 p).image (fun j => j*p+3)
  have ht : T.card ≤ (Finset.Icc 2 p).card := Finset.card_image_le
  rw [Nat.card_Icc] at ht
  have h1 := Finset.card_insert_le (2*p+2) T
  have h2 := Finset.card_insert_le (p+1) (insert (2*p+2) T)
  change (insert (p+1) (insert (2*p+2) T)).card ≤ p+1
  omega

lemma subset {p : ℕ} (hp : 5 ≤ p) : holes p ⊆ Finset.Icc 1 (p*(p+1)+3) := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hr
  · exact Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩
  rcases Finset.mem_insert.mp hr with rfl | hr
  · exact Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hr
  have h := Nat.mul_le_mul_right p (Finset.mem_Icc.mp hj).2
  exact Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩

/-- In the middle p terms there is a point jp+3 strictly before the top endpoint. -/
lemma residue_hit {p a d : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hd : 0 < d) (hlt : d < p) (he : a+(p+1)*d ≤ p*(p+1)+3) :
    ∃ i, 1 ≤ i ∧ i ≤ p ∧ ∃ j ≤ p, a+i*d = j*p+3 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hdz : (d : ZMod p) ≠ 0 := fun h =>
    (Nat.not_dvd_of_pos_of_lt hd hlt) ((ZMod.natCast_eq_zero_iff _ _).mp h)
  let t : ZMod p := (3 - ((a : ZMod p)+d))/d
  let y := a+(t.val+1)*d
  have ht := t.val_lt
  have hz : (y : ZMod p) = (3 : ℕ) := by
    simp only [y, Nat.cast_add, Nat.cast_mul, Nat.cast_one, ZMod.natCast_zmod_val]
    dsimp [t]
    field_simp
    ring
  have hmod : y % p = 3 := by
    have h := (ZMod.natCast_eq_natCast_iff' y 3 p).mp hz
    rwa [Nat.mod_eq_of_lt (show 3 < p by omega)] at h
  have hy := Nat.mod_add_div y p
  rw [hmod] at hy
  have htop : y < p*(p+1)+3 := by
    have h := Nat.mul_le_mul_right d (show t.val+2 ≤ p+1 by omega)
    dsimp [y]
    nlinarith
  have hj : y/p ≤ p := by
    by_contra! h
    have hm := Nat.mul_le_mul_left p h
    nlinarith
  refine ⟨t.val+1, by omega, by omega, y/p, hj, ?_⟩
  change y = y / p * p + 3
  simpa [Nat.add_comm, Nat.mul_comm] using hy.symm

/-- All divisors of p−1 and all differences above (p+2)/2 are protected. -/
theorem hits {p a d : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (ha : 1 ≤ a) (hd : 0 < d)
    (he : a+(p+1)*d ≤ p*(p+1)+3) (kind : d ∣ p-1 ∨ p+2 < 2*d) :
    ∃ i < p+2, a+i*d ∈ holes p := by
  by_cases heq : d = p
  · subst d
    have ha3 : a ≤ 3 := by nlinarith
    interval_cases a
    · exact ⟨1, by omega, by simpa [Nat.add_comm] using first p⟩
    · exact ⟨2, by omega, by simpa [Nat.add_comm] using second p⟩
    · exact ⟨2, by omega, by simpa [Nat.add_comm] using tail (p:=p) (j:=2) le_rfl (by omega)⟩
  have hlt : d < p := by
    by_contra! h
    have hgt : p+1 ≤ d := by omega
    have hm := Nat.mul_le_mul_left (p+1) hgt
    nlinarith
  obtain ⟨i, hi, hi', j, hj, hy⟩ := residue_hit hp h5 hd hlt he
  by_cases h2j : 2 ≤ j
  · exact ⟨i, by omega, hy ▸ tail h2j hj⟩
  have hj1 : j ≤ 1 := by omega
  have ha' : a ≤ p+3 := by
    have hm := Nat.mul_le_mul_right p hj1
    nlinarith
  by_cases hd1 : d = 1
  · subst d
    have hit (v : ℕ) (l : a ≤ v) (u : v ≤ a+p+1) (hv : v ∈ holes p) :
        ∃ i < p+2, a+i*1 ∈ holes p := by
      refine ⟨v-a, by omega, ?_⟩
      simpa [Nat.add_sub_of_le l] using hv
    by_cases h : a ≤ p+1
    · exact hit _ h (by omega) (first p)
    · exact hit _ (by omega) (by omega) (second p)
  have hd2 : 2 ≤ d := by omega
  rcases Nat.eq_zero_or_pos j with rfl | hpositive
  · simp only [zero_mul, zero_add] at hy
    have hione : i = 1 := by
      by_contra! h
      have hm := Nat.mul_le_mul_right d (show 2 ≤ i by omega)
      nlinarith
    have hh : a+(i+p)*d = d*p+3 := by nlinarith
    exact ⟨i+p, by omega, hh ▸ tail hd2 hlt.le⟩
  · have hone : j = 1 := by omega
    rw [hone, one_mul] at hy
    rcases kind with hdiv | hwide
    · obtain ⟨z,hz⟩ := hdiv
      have hdif : d*z+1 = p := by omega
      have hlast : 2*p+2 ≤ a+(p+1)*d := by
        have hm := Nat.mul_le_mul_left (p+1) hd2
        nlinarith
      have hh : a+(i+z)*d = 2*p+2 := by nlinarith
      have hbound : i+z < p+2 := by
        by_contra! h
        have hm := Nat.mul_le_mul_right d h
        nlinarith
      exact ⟨i+z, hbound, hh ▸ second p⟩
    · have hione : i = 1 := by
        by_contra! h
        have hm := Nat.mul_le_mul_right d (show 2 ≤ i by omega)
        nlinarith
      have hh : a+(i+p)*d = (d+1)*p+3 := by nlinarith
      exact ⟨i+p, by omega, hh ▸ tail (by omega) (by omega)⟩

/-- Every intermediate difference outside the displayed classes has an explicit missed
progression starting at p+3−2d. This makes the range of protected differences exact. -/
theorem misses {p d : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hd : 0 < d)
    (hn : ¬ d ∣ p-1) (hshort : 2*d ≤ p+2) :
    ∃ a, 1 ≤ a ∧ a+(p+1)*d ≤ p*(p+1)+3 ∧
      ∀ i < p+2, a+i*d ∉ holes p := by
  have hodd := hp.odd_of_ne_two (show p ≠ 2 by omega)
  obtain ⟨z,hz⟩ := hodd
  have heven : 2 ∣ p-1 := ⟨z, by omega⟩
  have h3 : 3 ≤ d := by
    by_contra! hs
    interval_cases d <;> simp_all
  have hlt : d < p := by omega
  let a := p+3-2*d
  have ha : a+2*d = p+3 := by dsimp [a]; omega
  have hdle : (p+1)*d ≤ (p+1)*p := Nat.mul_le_mul_left _ hlt.le
  have hend : a+(p+1)*d ≤ p*(p+1)+3 := by
    have h := Nat.mul_le_mul_left (p-1) (show d ≤ p by omega)
    have hsub : p-1+1=p := by omega
    nlinarith
  refine ⟨a, by dsimp [a]; omega, hend, ?_⟩
  intro i hi hm
  rcases Finset.mem_insert.mp hm with hfirst | hrest
  · have hsmall : i < 2 := by
      by_contra! hh
      have hh' := Nat.mul_le_mul_right d hh
      omega
    interval_cases i <;> simp_all <;> omega
  rcases Finset.mem_insert.mp hrest with hsecond | htail
  · apply hn
    refine ⟨i-2, ?_⟩
    rw [Nat.mul_sub, Nat.mul_comm d i, Nat.mul_comm d 2]
    omega
  obtain ⟨j,hj,heq⟩ := Finset.mem_image.mp htail
  have hjl := (Finset.mem_Icc.mp hj).1
  have hjp : (j-1)*p = i*d-2*d := by
    rw [Nat.sub_mul, one_mul]
    omega
  have hdv : d ∣ (j-1)*p := by
    rw [hjp]
    exact Nat.dvd_sub (dvd_mul_left d i) (dvd_mul_left d 2)
  have hc : d.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd hlt)).symm
  have hstep : d ∣ j-1 := hc.dvd_of_dvd_mul_right hdv
  have hjbig : d ≤ j-1 := Nat.le_of_dvd (by omega) hstep
  have hmul := Nat.mul_le_mul_right p (show d+1 ≤ j by omega)
  have hmuli := Nat.mul_le_mul_right d (show i ≤ p+1 by omega)
  nlinarith

theorem exact_differences {p d : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hd : 0 < d) :
    (∀ a, 1 ≤ a → a+(p+1)*d ≤ p*(p+1)+3 → ∃ i < p+2, a+i*d ∈ holes p) ↔
      d ∣ p-1 ∨ p+2 < 2*d := by
  constructor
  · intro h
    by_contra! hbad
    obtain ⟨a,ha,he,hmiss⟩ := misses hp h5 hd hbad.1 hbad.2
    obtain ⟨i,hi,hh⟩ := h a ha he
    exact hmiss i hi hh
  · intro kind a ha he
    exact hits hp h5 ha hd he kind

/-- No fixed finite initial list of differences, even with every difference above (p+2)/2, can force the upper
bound of Conjecture 4.1 uniformly over all primes with p+2 composite. -/
theorem obstruction (D B : ℕ) :
    ∃ p > B, p.Prime ∧ ¬(p+2).Prime ∧
      ∃ H : Finset ℕ, H ⊆ Finset.Icc 1 (p*(p+1)+3) ∧ H.card ≤ p+1 ∧
        ∀ d, 0 < d → (d ≤ D ∨ p+2 < 2*d) → ∀ a, 1 ≤ a →
          a+(p+1)*d ≤ p*(p+1)+3 → ∃ i < p+2, a+i*d ∈ H := by
  let M := 3 * D.factorial
  have hm : M ≠ 0 := Nat.mul_ne_zero (by decide) (Nat.factorial_ne_zero D)
  obtain ⟨p,hp,hlarge,hcongr⟩ := Nat.exists_prime_gt_modEq_one (max (max B D) 5) hm
  have h5 : 5 ≤ p := by omega
  have hM : M ∣ p-1 := hcongr.symm.dvd'
  have hthree : 3 ∣ p-1 := (dvd_mul_right 3 D.factorial).trans hM
  have hcomp : ¬(p+2).Prime := by
    intro hprime
    obtain ⟨z,hz⟩ := hthree
    have h3 : 3 ∣ p+2 := ⟨z+1, by omega⟩
    rcases (Nat.dvd_prime hprime).mp h3 with h | h <;> omega
  refine ⟨p, by omega, hp, hcomp, holes p, subset h5, cap h5, ?_⟩
  intro d hd hkind a ha hlast
  apply hits hp h5 ha hd hlast
  rcases hkind with hsmall | heq
  · left
    exact (Nat.dvd_factorial hd hsmall).trans ((dvd_mul_left D.factorial 3).trans hM)
  · exact Or.inr heq

end Erdos142FiniteDifferences

namespace Erdos142FiniteDifferences.Family

def holes (p t : ℕ) : Finset ℕ :=
  insert (p+1) (insert (t*p+2) ((Finset.Icc 2 p).image (fun j => j*p+3)))

lemma first (p t : ℕ) : p+1 ∈ holes p t := Finset.mem_insert_self _ _

lemma second (p t : ℕ) : t*p+2 ∈ holes p t :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

lemma tail {p j t : ℕ} (hl : 2 ≤ j) (hu : j ≤ p) : j*p+3 ∈ holes p t := by
  apply Finset.mem_insert_of_mem
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hl,hu⟩, rfl⟩

lemma cap {p t : ℕ} (hp : 5 ≤ p) : (holes p t).card ≤ p+1 := by
  let S := (Finset.Icc 2 p).image (fun j => j*p+3)
  have hs : S.card ≤ (Finset.Icc 2 p).card := Finset.card_image_le
  rw [Nat.card_Icc] at hs
  have h1 := Finset.card_insert_le (t*p+2) S
  have h2 := Finset.card_insert_le (p+1) (insert (t*p+2) S)
  change (insert (p+1) (insert (t*p+2) S)).card ≤ p+1
  omega

lemma subset {p t : ℕ} (hp : 5 ≤ p) (ht : t ≤ p+1) :
    holes p t ⊆ Finset.Icc 1 (p*(p+1)+3) := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hr
  · exact Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩
  rcases Finset.mem_insert.mp hr with rfl | hr
  · have h := Nat.mul_le_mul_right p ht
    exact Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hr
  have h := Nat.mul_le_mul_right p (Finset.mem_Icc.mp hj).2
  exact Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩

/-- Moving the exceptional residue-2 hole permits an exact choice of protected
differences in the lower half of the allowed interval. -/
theorem hits {p t a d : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (ht2 : 2 ≤ t) (htp : t ≤ p+1) (ha : 1 ≤ a) (hd : 0 < d)
    (hend : a+(p+1)*d ≤ p*(p+1)+3)
    (kind : d ≤ 2 ∨ p+2 < 2*d ∨ (t ≤ d ∧ d ∣ (t-1)*p-1)) :
    ∃ i < p+2, a+i*d ∈ holes p t := by
  by_cases hdp : d=p
  · subst d
    have ha3 : a ≤ 3 := by nlinarith
    interval_cases a
    · exact ⟨1, by omega, by simpa [Nat.add_comm] using first p t⟩
    · exact ⟨t, by omega, by simpa [Nat.add_comm] using second p t⟩
    · exact ⟨2, by omega, by simpa [Nat.add_comm] using tail (t:=t) (p:=p) (j:=2) le_rfl (by omega)⟩
  have hlt : d < p := by
    by_contra! h
    have hgt : p+1 ≤ d := by omega
    have hm := Nat.mul_le_mul_left (p+1) hgt
    nlinarith
  obtain ⟨i,hi,hi',j,hj,hy⟩ := residue_hit hp h5 hd hlt hend
  by_cases hj2 : 2 ≤ j
  · exact ⟨i, by omega, hy ▸ tail hj2 hj⟩
  have hj1 : j ≤ 1 := by omega
  have ha' : a ≤ p+3 := by
    have h := Nat.mul_le_mul_right p hj1
    nlinarith
  by_cases hd1 : d=1
  · subst d
    have hit (v : ℕ) (l : a ≤ v) (u : v ≤ a+p+1) (hv : v ∈ holes p t) :
        ∃ i < p+2, a+i*1 ∈ holes p t := by
      exact ⟨v-a, by omega, by simpa [Nat.add_sub_of_le l] using hv⟩
    by_cases h : a ≤ p+1
    · exact hit _ h (by omega) (first p t)
    · exact hit _ (by omega) (by omega) (tail (p:=p) (t:=t) (j:=2) le_rfl (by omega))
  have hd2 : 2 ≤ d := by omega
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · simp only [zero_mul,zero_add] at hy
    have hi1 : i=1 := by
      by_contra! h
      have hm := Nat.mul_le_mul_right d (show 2 ≤ i by omega)
      nlinarith
    have hh : a+(i+p)*d=d*p+3 := by nlinarith
    exact ⟨i+p,by omega,hh ▸ tail hd2 hlt.le⟩
  have hone : j=1 := by omega
  rw [hone, one_mul] at hy
  rcases kind with hdsmall | hwide | ⟨htd,hdiv⟩
  · have hd' : d = 2 := by omega
    subst d
    have hh : a+(i-1)*2=p+1 := by omega
    exact ⟨i-1,by omega, hh ▸ first p t⟩
  · have hi1 : i=1 := by
      by_contra! h
      have hm := Nat.mul_le_mul_right d (show 2 ≤ i by omega)
      nlinarith
    have hh : a+(i+p)*d=(d+1)*p+3 := by nlinarith
    exact ⟨i+p,by omega,hh ▸ tail (by omega) (by omega)⟩
  · obtain ⟨z,hz⟩ := hdiv
    rw [Nat.sub_mul,one_mul] at hz
    have hbig := Nat.mul_le_mul_right p ht2
    have hex : d*z+p+3=t*p+2 := by omega
    have hlast : t*p+2 ≤ a+(p+1)*d := by
      have hm := Nat.mul_le_mul_right p htd
      nlinarith
    have hh : a+(i+z)*d=t*p+2 := by nlinarith
    have hbound : i+z < p+2 := by
      by_contra! h
      have hm := Nat.mul_le_mul_right d h
      nlinarith
    exact ⟨i+z,hbound,hh ▸ second p t⟩

theorem misses {p t d : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hd3 : 3 ≤ d) (hshort : 2*d ≤ p+2) (hn : ¬(t ≤ d ∧ d ∣ (t-1)*p-1)) :
    ∃ a, 1 ≤ a ∧ a+(p+1)*d ≤ p*(p+1)+3 ∧
      ∀ i < p+2, a+i*d ∉ holes p t := by
  have hlt : d < p := by omega
  let a := p+3-2*d
  have ha : a+2*d=p+3 := by dsimp [a]; omega
  have hend : a+(p+1)*d ≤ p*(p+1)+3 := by
    have h := Nat.mul_le_mul_left (p-1) hlt.le
    have hsub : p-1+1=p := by omega
    nlinarith
  refine ⟨a,by dsimp [a]; omega,hend,?_⟩
  intro i hi hmem
  rcases Finset.mem_insert.mp hmem with hfirst | hr
  · have hsmall : i<2 := by
      by_contra! hh
      have hm := Nat.mul_le_mul_right d hh
      omega
    interval_cases i <;> simp_all <;> omega
  rcases Finset.mem_insert.mp hr with hsecond | hr
  · apply hn
    constructor
    · by_contra! hh
      have hm := Nat.mul_le_mul_right p hh
      have hm' := Nat.mul_le_mul_right d (show i≤p+1 by omega)
      nlinarith
    · refine ⟨i-2, ?_⟩
      rw [Nat.sub_mul, one_mul, Nat.mul_sub, Nat.mul_comm d i, Nat.mul_comm d 2]
      omega
  obtain ⟨j,hj,heq⟩ := Finset.mem_image.mp hr
  have hjl := (Finset.mem_Icc.mp hj).1
  have hjp : (j-1)*p=i*d-2*d := by rw [Nat.sub_mul,one_mul]; omega
  have hdv : d ∣ (j-1)*p := by
    rw [hjp]
    exact Nat.dvd_sub (dvd_mul_left d i) (dvd_mul_left d 2)
  have hc : d.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hlt)).symm
  have hstep : d ∣ j-1 := hc.dvd_of_dvd_mul_right hdv
  have hjbig : d ≤ j-1 := Nat.le_of_dvd (by omega) hstep
  have hm := Nat.mul_le_mul_right p (show d+1 ≤ j by omega)
  have hm' := Nat.mul_le_mul_right d (show i≤p+1 by omega)
  nlinarith

theorem exact_differences {p t d : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (ht2 : 2 ≤ t)
    (htp : t ≤ p+1) (hd : 0 < d) :
    (∀ a, 1 ≤ a → a+(p+1)*d ≤ p*(p+1)+3 → ∃ i < p+2, a+i*d ∈ holes p t) ↔
      d ≤ 2 ∨ p+2 < 2*d ∨ (t ≤ d ∧ d ∣ (t-1)*p-1) := by
  constructor
  · intro h
    by_contra! hn
    have hn' : ¬(t ≤ d ∧ d ∣ (t-1)*p-1) := by
      rintro ⟨hl,hr⟩
      exact hn.2.2 hl hr
    obtain ⟨a,ha,he,hm⟩ := misses hp h5 (by omega) hn.2.1 hn'
    obtain ⟨i,hi,hx⟩ := h a ha he
    exact hm i hi hx
  · intro h a ha he
    exact hits hp h5 ht2 htp ha hd he h

/-- Every single intermediate difference can be protected in addition to 1, 2
and all upper-half differences at the exact interval length of the conjecture. -/
theorem one_middle {p d : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hd3 : 3 ≤ d)
    (hs : 2*d ≤ p+2) :
    ∃ H : Finset ℕ, H ⊆ Finset.Icc 1 (p*(p+1)+3) ∧ H.card ≤ p+1 ∧
      ∀ q, 0 < q → (q ≤ 2 ∨ p+2 < 2*q ∨ q=d) → ∀ a, 1 ≤ a →
        a+(p+1)*q ≤ p*(p+1)+3 → ∃ i < p+2, a+i*q ∈ H := by
  let _ : NeZero d := ⟨by omega⟩
  have hdlt : d < p := by omega
  have hc : p.Coprime d :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hdlt)
  let u : ℕ := ((p : ZMod d)⁻¹).val
  have hu : u < d := ZMod.val_lt _
  have hcast : ((u*p : ℕ) : ZMod d) = (1 : ℕ) := by
    simpa [u] using (ZMod.val_inv_mul hc)
  have hmod := (ZMod.natCast_eq_natCast_iff (u*p) 1 d).mp hcast
  have hpos : 0 < u := by
    by_contra! h
    have hu0 : u=0 := by omega
    have hdv : d ∣ 1 := by simpa [hu0] using hmod.dvd'
    have := Nat.le_of_dvd (by decide : 0 < 1) hdv
    omega
  have hdiv : d ∣ u*p-1 := hmod.symm.dvd'
  refine ⟨holes p (u+1), subset h5 (by omega), cap h5, ?_⟩
  intro q hq hk a ha he
  apply hits hp h5 (by omega) (by omega) ha hq he
  rcases hk with hsmall | hlarge | rfl
  · exact Or.inl hsmall
  · exact Or.inr (Or.inl hlarge)
  · exact Or.inr (Or.inr ⟨by omega, by simpa using hdiv⟩)

end Erdos142FiniteDifferences.Family

namespace Erdos142FiniteDifferences.Centered

def holes (p : ℕ) : Finset ℕ :=
  insert (p+1) (insert (2*p+3) ((Finset.Icc 2 p).image (fun j => j*p+2)))

lemma first (p : ℕ) : p+1 ∈ holes p := Finset.mem_insert_self _ _

lemma second (p : ℕ) : 2*p+3 ∈ holes p :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

lemma tail {p j : ℕ} (hl : 2 ≤ j) (hu : j ≤ p) : j*p+2 ∈ holes p := by
  apply Finset.mem_insert_of_mem
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hl,hu⟩, rfl⟩

lemma cap {p : ℕ} (hp : 5 ≤ p) : (holes p).card ≤ p+1 := by
  let T := (Finset.Icc 2 p).image (fun j => j*p+2)
  have ht : T.card ≤ (Finset.Icc 2 p).card := Finset.card_image_le
  rw [Nat.card_Icc] at ht
  have h1 := Finset.card_insert_le (2*p+3) T
  have h2 := Finset.card_insert_le (p+1) (insert (2*p+3) T)
  change (insert (p+1) (insert (2*p+3) T)).card ≤ p+1
  omega

lemma subset {p : ℕ} (hp : 5 ≤ p) : holes p ⊆ Finset.Icc 1 (p*(p+1)+3) := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hr
  · exact Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩
  rcases Finset.mem_insert.mp hr with rfl | hr
  · exact Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hr
  have h := Nat.mul_le_mul_right p (Finset.mem_Icc.mp hj).2
  exact Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩

lemma residue_two {p a d : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hd2 : 2 ≤ d) (hlt : d < p) (he : a+(p+1)*d ≤ p*(p+1)+3) :
    ∃ i, 1 ≤ i ∧ i ≤ p ∧ ∃ j ≤ p, a+i*d = j*p+2 := by
  have hd : 0 < d := by omega
  let _ : Fact p.Prime := ⟨hp⟩
  have hdz : (d : ZMod p) ≠ 0 := fun h =>
    (Nat.not_dvd_of_pos_of_lt hd hlt) ((ZMod.natCast_eq_zero_iff _ _).mp h)
  let t : ZMod p := (2 - ((a : ZMod p)+d))/d
  let y := a+(t.val+1)*d
  have ht := t.val_lt
  have hz : (y : ZMod p) = (2 : ℕ) := by
    simp only [y, Nat.cast_add, Nat.cast_mul, Nat.cast_one, ZMod.natCast_zmod_val]
    dsimp [t]
    field_simp
    ring
  have hmod : y % p = 2 := by
    have h := (ZMod.natCast_eq_natCast_iff' y 2 p).mp hz
    rwa [Nat.mod_eq_of_lt (show 2 < p by omega)] at h
  have hy := Nat.mod_add_div y p
  rw [hmod] at hy
  have htop : y < p*(p+1)+2 := by
    have h := Nat.mul_le_mul_right d (show t.val+2 ≤ p+1 by omega)
    dsimp [y]
    nlinarith
  have hj : y/p ≤ p := by
    by_contra! h
    have hm := Nat.mul_le_mul_left p h
    nlinarith
  refine ⟨t.val+1, by omega, by omega, y/p, hj, ?_⟩
  change y = y / p * p + 2
  simpa [Nat.add_comm, Nat.mul_comm] using hy.symm

theorem hits {p a d : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (ha : 1 ≤ a) (hd : 0 < d)
    (he : a+(p+1)*d ≤ p*(p+1)+3) (kind : d ∣ p+1 ∨ p+1 < 2*d) :
    ∃ i < p+2, a+i*d ∈ holes p := by
  by_cases heq : d=p
  · subst d
    have ha3 : a ≤ 3 := by nlinarith
    interval_cases a
    · exact ⟨1, by omega, by simpa [Nat.add_comm] using first p⟩
    · exact ⟨2, by omega, by simpa [Nat.add_comm] using tail (p:=p) (j:=2) le_rfl (by omega)⟩
    · exact ⟨2, by omega, by simpa [Nat.add_comm] using second p⟩
  have hlt : d < p := by
    by_contra! h
    have hgt : p+1 ≤ d := by omega
    have hm := Nat.mul_le_mul_left (p+1) hgt
    nlinarith
  by_cases hone : d=1
  · subst d
    obtain ⟨i,hi,hip,j,hj,hy⟩ := Erdos142FiniteDifferences.residue_hit hp h5 hd hlt he
    by_cases hj2 : 2 ≤ j
    · have h : a+(i-1)*1=j*p+2 := by omega
      exact ⟨i-1,by omega,h ▸ tail hj2 hj⟩
    have hm := Nat.mul_le_mul_right p (show j ≤ 1 by omega)
    have ha' : a ≤ p+2 := by omega
    have hit (v : ℕ) (l : a ≤ v) (u : v ≤ a+p+1) (hv : v ∈ holes p) :
        ∃ i < p+2, a+i*1 ∈ holes p := by
      exact ⟨v-a, by omega, by simpa [Nat.add_sub_of_le l] using hv⟩
    by_cases h : a ≤ p+1
    · exact hit _ h (by omega) (first p)
    · exact hit _ (by omega) (by omega) (tail (p:=p) (j:=2) le_rfl (by omega))
  have hd2 : 2 ≤ d := by omega
  obtain ⟨i,hi,hip,j,hj,hy⟩ := residue_two hp h5 hd2 hlt he
  by_cases hj2 : 2 ≤ j
  · exact ⟨i,by omega,hy ▸ tail hj2 hj⟩
  have hj1 : j=1 := by
    cases j with
    | zero =>
      have hm := Nat.mul_le_mul_right d hi
      simp only [zero_mul,zero_add] at hy
      omega
    | succ j => omega
  rw [hj1,one_mul] at hy
  rcases kind with hdiv | hwide
  · obtain ⟨z,hz⟩ := hdiv
    have hlast : 2*p+3 ≤ a+(p+1)*d := by
      have hm := Nat.mul_le_mul_left (p+1) hd2
      nlinarith
    have hh : a+(i+z)*d = 2*p+3 := by nlinarith
    have hb : i+z < p+2 := by
      by_contra! h
      have hm := Nat.mul_le_mul_right d h
      nlinarith
    exact ⟨i+z,hb,hh ▸ second p⟩
  · have hi1 : i=1 := by
      by_contra! h
      have hm := Nat.mul_le_mul_right d (show 2 ≤ i by omega)
      nlinarith
    have hh : a+(i+p)*d=(d+1)*p+2 := by nlinarith
    exact ⟨i+p,by omega,hh ▸ tail (by omega) (by omega)⟩

theorem misses {p d : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hd : 0 < d)
    (hn : ¬ d ∣ p+1) (hshort : 2*d ≤ p+1) :
    ∃ a, 1 ≤ a ∧ a+(p+1)*d ≤ p*(p+1)+3 ∧
      ∀ i < p+2, a+i*d ∉ holes p := by
  have hd2 : 2 ≤ d := by
    by_contra! h
    have hh : d=1 := by omega
    simp_all
  have hlt : d < p := by omega
  let a := p+2-2*d
  have ha : a+2*d=p+2 := by dsimp [a]; omega
  have hend : a+(p+1)*d ≤ p*(p+1)+3 := by
    have h := Nat.mul_le_mul_left (p-1) hlt.le
    have hsub : p-1+1=p := by omega
    nlinarith
  refine ⟨a,by dsimp [a]; omega,hend,?_⟩
  intro i hi hm
  rcases Finset.mem_insert.mp hm with hfirst | hr
  · have hsmall : i<2 := by
      by_contra! hh
      have h := Nat.mul_le_mul_right d hh
      omega
    interval_cases i <;> simp_all <;> omega
  rcases Finset.mem_insert.mp hr with hsecond | htail
  · apply hn
    refine ⟨i-2,?_⟩
    rw [Nat.mul_sub,Nat.mul_comm d i,Nat.mul_comm d 2]
    omega
  obtain ⟨j,hj,heq⟩ := Finset.mem_image.mp htail
  have hjl := (Finset.mem_Icc.mp hj).1
  have hjp : (j-1)*p = i*d-2*d := by
    rw [Nat.sub_mul, one_mul]
    omega
  have hdv : d ∣ (j-1)*p := by
    rw [hjp]
    exact Nat.dvd_sub (dvd_mul_left d i) (dvd_mul_left d 2)
  have hc : d.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd hlt)).symm
  have hstep : d ∣ j-1 := hc.dvd_of_dvd_mul_right hdv
  have hjbig : d ≤ j-1 := Nat.le_of_dvd (by omega) hstep
  have hmul := Nat.mul_le_mul_right p (show d+1 ≤ j by omega)
  have hmuli := Nat.mul_le_mul_right d (show i ≤ p+1 by omega)
  nlinarith


theorem exact_differences {p d : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hd : 0 < d) :
    (∀ a, 1 ≤ a → a+(p+1)*d ≤ p*(p+1)+3 → ∃ i < p+2, a+i*d ∈ holes p) ↔
    d ∣ p+1 ∨ p+1 < 2*d := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨a,ha,he,hm⟩ := misses hp h5 hd hn.1 hn.2
    obtain ⟨i,hi,hh⟩ := h a ha he
    exact hm i hi hh
  · intro h a ha he
    exact hits hp h5 ha hd he h

/-- The obstruction persists with every prime factor of the composite length
larger than the prescribed cutoff. -/
theorem rough_composite_obstruction (D B : ℕ) :
    ∃ p > B, p.Prime ∧ ¬(p+2).Prime ∧
      (∀ q, 2 ≤ q → q ≤ D → ¬ q ∣ p+2) ∧
      ∃ H : Finset ℕ, H ⊆ Finset.Icc 1 (p*(p+1)+3) ∧ H.card ≤ p+1 ∧
        ∀ d, 0 < d → (d ≤ D ∨ p+1 < 2*d) → ∀ a, 1 ≤ a →
          a+(p+1)*d ≤ p*(p+1)+3 → ∃ i < p+2, a+i*d ∈ H := by
  let F := (max 2 D).factorial
  have hpos : 0 < F := Nat.factorial_pos _
  have heven : 2 ∣ F := Nat.dvd_factorial (by decide) (le_max_left _ _)
  have h2 : 2 ≤ F := Nat.le_of_dvd hpos heven
  have hc1 : (F-1).Coprime F := by
    have h : F-1 + 1 = F := by omega
    exact h ▸ (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (F-1)))
  have hc2 : (F-1).Coprime (F+1) := by
    have h : F+1 = (F-1)+2 := by omega
    rw [h, Nat.coprime_self_add_right, Nat.coprime_two_right]
    obtain ⟨z,hz⟩ := heven
    exact ⟨z-1, by omega⟩
  have hc : (F-1).Coprime (F*(F+1)) := Nat.coprime_mul_iff_right.mpr ⟨hc1,hc2⟩
  obtain ⟨p,hl,hp,hcong⟩ := Nat.forall_exists_prime_gt_and_modEq (max (max B (F+1)) 5)
    (q:=F*(F+1)) (a:=F-1) (Nat.mul_ne_zero (by omega) (by omega)) hc
  have hbig : F+1 < p := by omega
  have h5 : 5 ≤ p := by omega
  have hm : F*(F+1) ∣ p-(F-1) := hcong.symm.dvd'
  have hF : F ∣ p+1 := by
    obtain ⟨z,hz⟩ := (dvd_mul_right F (F+1)).trans hm
    refine ⟨z+1,?_⟩
    rw [Nat.mul_add_one]
    omega
  have hnext : F+1 ∣ p+2 := by
    obtain ⟨z,hz⟩ := (dvd_mul_left (F+1) F).trans hm
    refine ⟨z+1,?_⟩
    rw [Nat.mul_add_one]
    omega
  have hcomp : ¬(p+2).Prime := by
    intro hp2
    rcases (Nat.dvd_prime hp2).mp hnext with h | h <;> omega
  refine ⟨p, by omega,hp,hcomp,?_,holes p,subset h5,cap h5,?_⟩
  · intro q hq hD hdiv
    have hqp1 : q ∣ p+1 :=
      (Nat.dvd_factorial (by omega) (le_trans hD (le_max_right 2 D))).trans hF
    have hq1 : q ∣ 1 := by simpa using Nat.dvd_sub hdiv hqp1
    have h := Nat.le_of_dvd (by decide : 0 < 1) hq1
    omega
  · intro d hd hkind a ha he
    apply hits hp h5 ha hd he
    rcases hkind with hsmall | hlarge
    · exact Or.inl ((Nat.dvd_factorial hd (le_trans hsmall (le_max_right 2 D))).trans hF)
    · exact Or.inr hlarge

end Erdos142FiniteDifferences.Centered
