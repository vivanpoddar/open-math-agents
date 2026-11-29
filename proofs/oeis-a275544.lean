import OMAStatements.S_oeis_a275544
import Mathlib

open OMA.S_oeis_a275544

namespace OMA.P

lemma neg_out (i : ℕ) : outcomes (-1) i = (outcomes 1 i).image (fun x => -x) := by
  induction i with
  | zero => simp [outcomes]
  | succ k ih =>
    show (outcomes (-1) k).image (fun x => x / 2) ∪ (outcomes (-1) k).image (fun x => 3 * x + (-1)) =
      ((outcomes 1 k).image (fun x => x / 2) ∪ (outcomes 1 k).image (fun x => 3 * x + 1)).image
        (fun x => -x)
    rw [ih, Finset.image_union, Finset.image_image, Finset.image_image, Finset.image_image,
      Finset.image_image]
    have h1 : ((fun x : ℚ => x / 2) ∘ fun x => -x) = ((fun x : ℚ => -x) ∘ fun x => x / 2) := by
      funext x; simp only [Function.comp]; ring
    have h2 : ((fun x : ℚ => 3 * x + (-1)) ∘ fun x => -x) =
        ((fun x : ℚ => -x) ∘ fun x => 3 * x + 1) := by
      funext x; simp only [Function.comp]; ring
    rw [h1, h2]

end OMA.P

theorem OMA.solution : type_of% @OMA.S_oeis_a275544.main := by
  intro i
  unfold a aMinus
  rw [OMA.P.neg_out, Finset.card_image_of_injective _ neg_injective]
