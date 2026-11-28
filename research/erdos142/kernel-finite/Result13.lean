import Case13Unsat
import Model13

namespace Case13

theorem upper (H : Finset ℕ) (hit : Hits 185 15 H) : 14 < H.card := by
  by_contra! budget
  exact contradiction (facts_of_hits H hit budget)

theorem upper_one_based (H : Finset ℕ)
    (hit : ∀ a d : ℕ, 1≤a → 1≤d → a+(15-1)*d≤185 → ∃ j<15, a+j*d∈H) :
    14 < H.card := by
  let G := H.image (fun x => x-1)
  have hG : Hits 185 15 G := by
    intro a d hd he
    obtain ⟨j,hj,hm⟩ := hit (a+1) d (by omega) hd (by omega)
    exact ⟨j,hj,Finset.mem_image.mpr ⟨a+1+j*d,hm,by omega⟩⟩
  exact (upper G hG).trans_le Finset.card_image_le

end Case13
#print axioms Case13.upper
#print axioms Case13.upper_one_based
