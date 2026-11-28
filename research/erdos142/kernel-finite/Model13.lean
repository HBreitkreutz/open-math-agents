import Mathlib
import Case13Base

namespace Case13
open Finset

def Hits (N k : ℕ) (H : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → a+(k-1)*d < N → ∃ j < k, a+j*d ∈ H

def count (H : Finset ℕ) (i : ℕ) := (H.filter (· < i)).card

private lemma count_step (H : Finset ℕ) (i : ℕ) :
    count H (i+1) = count H i + if i∈H then 1 else 0 := by
  by_cases hi : i ∈ H
  · have he : H.filter (· < i+1) = insert i (H.filter (· < i)) := by
      ext x
      simp only [mem_filter,mem_insert]
      by_cases hx : x=i
      · subst x
        simp [hi]
      · constructor
        · rintro ⟨hxH,hl⟩
          exact Or.inr ⟨hxH,by omega⟩
        · rintro (h | ⟨hxH,hl⟩)
          · contradiction
          · exact ⟨hxH,by omega⟩
    unfold count
    rw [he, Finset.card_insert_of_notMem (by simp), if_pos hi]
  · have he : H.filter (· < i+1) = H.filter (· < i) := by
      ext x
      simp only [mem_filter]
      by_cases hx : x=i
      · subst x
        simp [hi]
      · exact and_congr_right fun _ => by omega
    unfold count
    rw [he, if_neg hi, Nat.add_zero]

def denotes (H : Finset ℕ) (v : ℕ) : Prop :=
  if v ≤ 185 then v-1 ∈ H else (v-186)%16 ≤ count H ((v-186)/16)

lemma denotes_point (H : Finset ℕ) {i : ℕ} (hi : i<185) :
    denotes H (i+1) ↔ i∈H := by simp [denotes,show i+1≤185 by omega]

lemma denotes_counter (H : Finset ℕ) (i j : ℕ) (hj : j<16) :
    denotes H (ctr i j) ↔ j ≤ count H i := by
  have first : ¬(1+185+j+16*i ≤ 185) := by omega
  have diff : 1+185+j+16*i-186=j+16*i := by omega
  simp only [denotes,ctr,if_neg first,diff,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hj,Nat.add_mul_div_left _ _ (by decide : 0<16),
    Nat.div_eq_of_lt hj,zero_add]

theorem facts_of_hits (H : Finset ℕ) (hit : Hits 185 15 H) (budget : H.card≤14) :
    Facts (denotes H) := by
  constructor
  · intro a d hd last n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
    obtain ⟨j,hj,hm⟩ := hit a d hd last
    have term (t : ℕ) (ht : t<15) : a+t*d∈H → denotes H (1+a+t*d) := by
      have h := Nat.mul_le_mul_right d (show t≤14 by omega)
      have h' : a+t*d<185 := by omega
      rw [show 1+a+t*d=(a+t*d)+1 by omega]
      exact (denotes_point H h').mpr
    interval_cases j <;> first
      | exact n0 (term 0 (by decide) hm)
      | exact n1 (term 1 (by decide) hm)
      | exact n2 (term 2 (by decide) hm)
      | exact n3 (term 3 (by decide) hm)
      | exact n4 (term 4 (by decide) hm)
      | exact n5 (term 5 (by decide) hm)
      | exact n6 (term 6 (by decide) hm)
      | exact n7 (term 7 (by decide) hm)
      | exact n8 (term 8 (by decide) hm)
      | exact n9 (term 9 (by decide) hm)
      | exact n10 (term 10 (by decide) hm)
      | exact n11 (term 11 (by decide) hm)
      | exact n12 (term 12 (by decide) hm)
      | exact n13 (term 13 (by decide) hm)
      | exact n14 (term 14 (by decide) hm)
  · intro i _ nh
    exact nh ((denotes_counter H i 0 (by decide)).mpr (Nat.zero_le _))
  · intro i q _ hq hprev hnext
    have a := (denotes_counter H i (q+1) (by omega)).mp hprev
    apply hnext
    apply (denotes_counter H (i+1) (q+1) (by omega)).mpr
    have hs := count_step H i
    by_cases h : i∈H <;> simp [h] at hs <;> omega
  · intro i q hi hq hprev hpoint hnext
    have a := (denotes_counter H i q (by omega)).mp hprev
    have x := (denotes_point H hi).mp hpoint
    have hs := count_step H i
    simp [x] at hs
    exact hnext ((denotes_counter H (i+1) (q+1) (by omega)).mpr (by omega))
  · intro h
    have hb := (denotes_counter H 185 15 (by decide)).mp h
    have hc : count H 185 ≤ H.card := Finset.card_filter_le _ _
    omega

end Case13
#print axioms Case13.facts_of_hits
