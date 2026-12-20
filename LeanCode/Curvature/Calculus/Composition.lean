import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring

/-!
# Chain rule by ordered partitions

Lemma 42.3 (`st:fm053-1:smooth-calculus`) and Theorem 6.16
(`st:hilbert-a:implicit-ball`). The coefficients are derivatives without
factorial denominators. Each block is enumerated increasingly and the blocks
are ordered by increasing maximum, including the empty partition at zero.
-/

open Filter Set Finset
open scoped ContDiff

noncomputable section

namespace Curvature.Calculus

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E' → F} {g : E → E'} {x : E} {m : ℕ}

/-- An individual term as an operator, before inserting any directions. -/
def chainTerm (f : E' → F) (g : E → E') (x : E) (π : OrderedFinpartition m) :
    E [×m]→L[ℝ] F :=
  π.compAlongOrderedFinpartition (iteratedFDeriv ℝ π.length f (g x))
    (fun i => iteratedFDeriv ℝ (π.partSize i) g x)

theorem chainTerm_apply (π : OrderedFinpartition m) (v : Fin m → E) :
    chainTerm f g x π v = iteratedFDeriv ℝ π.length f (g x)
      (fun i => iteratedFDeriv ℝ (π.partSize i) g x (v ∘ π.emb i)) := rfl

theorem chainTerm_bound (π : OrderedFinpartition m) :
    ‖chainTerm f g x π‖ ≤ ‖iteratedFDeriv ℝ π.length f (g x)‖ *
      ∏ i, ‖iteratedFDeriv ℝ (π.partSize i) g x‖ :=
  π.norm_compAlongOrderedFinpartition_le _ _

theorem chain_sum (hf : ContDiffAt ℝ m f (g x)) (hg : ContDiffAt ℝ m g x) :
    iteratedFDeriv ℝ m (f ∘ g) x = ∑ π : OrderedFinpartition m, chainTerm f g x π :=
  iteratedFDeriv_comp hf hg le_rfl

theorem composition_formula (hf : ContDiffAt ℝ m f (g x)) (hg : ContDiffAt ℝ m g x)
    (v : Fin m → E) :
    iteratedFDeriv ℝ m (f ∘ g) x v =
      ∑ π : OrderedFinpartition m, iteratedFDeriv ℝ π.length f (g x)
        (fun i => iteratedFDeriv ℝ (π.partSize i) g x (v ∘ π.emb i)) := by
  rw [chain_sum hf hg]
  simp only [_root_.sum_apply, chainTerm_apply]

/-- Retain separate bounds for the inner and outer derivatives at each order. -/
theorem chain_bound (hf : ContDiffAt ℝ m f (g x)) (hg : ContDiffAt ℝ m g x)
    {A B : ℕ → ℝ} (hF : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f (g x)‖ ≤ A i)
    (hG : ∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i g x‖ ≤ B i) :
    ‖iteratedFDeriv ℝ m (f ∘ g) x‖ ≤
      ∑ π : OrderedFinpartition m, A π.length * ∏ i, B (π.partSize i) := by
  rw [chain_sum hf hg]
  refine (norm_sum_le _ _).trans (sum_le_sum fun π _ => (chainTerm_bound π).trans ?_)
  exact mul_le_mul (hF _ π.length_le)
    (prod_le_prod (fun _ _ => norm_nonneg _)
      (fun i _ => hG _ (π.partSize_pos i) (π.partSize_le i)))
    (prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans (hF _ π.length_le))

/-- A single scale raised to the order, as used in the extension collars. -/
theorem chain_scale_bound (hf : ContDiffAt ℝ m f (g x)) (hg : ContDiffAt ℝ m g x)
    {C B L : ℝ} (hc : 1 ≤ C) (hb : 1 ≤ B) (hl : 0 ≤ L)
    (hF : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f (g x)‖ ≤ L)
    (hG : ∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i g x‖ ≤ C * B) :
    ‖iteratedFDeriv ℝ m (f ∘ g) x‖ ≤
      (Fintype.card (OrderedFinpartition m) : ℝ) * C ^ m * B ^ m * L := by
  have h := chain_bound hf hg (A := fun _ => L) (B := fun _ => C * B) hF hG
  refine h.trans ?_
  calc
    _ ≤ ∑ _π : OrderedFinpartition m, L * (C * B) ^ m := by
      refine sum_le_sum fun π _ => mul_le_mul_of_nonneg_left ?_ hl
      rw [prod_const, card_univ, Fintype.card_fin]
      exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hc hb) π.length_le
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_pow]; ring

/-- Smoothness is needed only on the indicated open domains. -/
theorem composition_on {O : Set E} {U : Set E'} (ho : IsOpen O) (hu : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g O) (hm : MapsTo g O U)
    (hx : x ∈ O) (v : Fin m → E) :
    iteratedFDeriv ℝ m (f ∘ g) x v =
      ∑ π : OrderedFinpartition m, iteratedFDeriv ℝ π.length f (g x)
        (fun i => iteratedFDeriv ℝ (π.partSize i) g x (v ∘ π.emb i)) := by
  have hle := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  exact composition_formula ((hf.of_le hle).contDiffAt (hu.mem_nhds (hm hx)))
    ((hg.of_le hle).contDiffAt (ho.mem_nhds hx)) v

end Curvature.Calculus
