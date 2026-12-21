import Curvature.Interpolation

/-!
# Transporting all quadratic decompositions

For Lemmas `st:fm062-1:scale` and `sc:sharp:interpolation`, keep
the ambient vector spaces algebraic. Only the endpoint norms
and the transfer of each decomposition enter the K estimate.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology
noncomputable section

namespace Curvature.Interpolation.Pair

variable {𝕜 Z E F W G H : Type*} [RCLike 𝕜]
    [AddCommGroup Z] [Module 𝕜 Z] [AddCommGroup W] [Module 𝕜 W]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    {P : Pair 𝕜 Z E F} {Q : Pair 𝕜 W G H}
    {x : Z} {y : W} {a b d r t s : ℝ}

/-- For each decomposition of x, a decomposition of y with
separate bounds on its two terms. -/
def Transfers (P : Pair 𝕜 Z E F) (Q : Pair 𝕜 W G H)
    (a b : ℝ) (x : Z) (y : W) : Prop :=
  ∀ u v, P.left u + P.right v = x → ∃ w z, Q.left w + Q.right z = y ∧
    ‖w‖ ≤ a * ‖u‖ ∧ ‖z‖ ≤ b * ‖v‖

theorem Transfers.mem (h : Transfers P Q a b x y) (hx : x ∈ P.total) : y ∈ Q.total := by
  obtain ⟨u,v,he⟩ := P.mem_total.mp hx
  obtain ⟨w,z,hy,_⟩ := h u v he
  exact Q.mem_total.mpr ⟨w,z,hy⟩

theorem Transfers.mono (h : Transfers P Q a b x y) {a' b' : ℝ}
    (ha : a ≤ a') (hb : b ≤ b') : Transfers P Q a' b' x y := by
  intro u v he
  obtain ⟨w,z,hy,hw,hz⟩ := h u v he
  exact ⟨w,z,hy,hw.trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _)),
    hz.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))⟩

theorem cost_scale {u : E} {v : F} {w : G} {z : H}
    (ha : 0 ≤ a) (hw : ‖w‖ ≤ a * ‖u‖) (hz : ‖z‖ ≤ b * ‖v‖) (he : r*b = a*t) :
    cost r w z ≤ a * cost t u v := by
  apply (sq_le_sq₀ (cost_nonneg ..) (mul_nonneg ha (cost_nonneg ..))).mp
  rw [cost_sq,mul_pow,cost_sq,mul_add,← mul_pow a ‖u‖]
  refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) hw 2) ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) (sq_nonneg r)).trans_eq ?_
  rw [← mul_pow,← mul_assoc,he,mul_assoc,mul_pow,mul_pow]

theorem Transfers.K_scale (h : Transfers P Q a b x y) (hx : x ∈ P.total)
    (ha : 0 ≤ a) (hr : 0 < r) (ht : 0 < t) (he : r*b = a*t) :
    Q.K r y ≤ a * P.K t x := by
  have H (u : E) (v : F) (hu : P.left u + P.right v = x) :
      Q.K r y ≤ a * cost t u v := by
    obtain ⟨w,z,hy,hw,hz⟩ := h u v hu
    exact (Q.K_le hr hy).trans (cost_scale ha hw hz he)
  rcases ha.eq_or_lt with h₀|h₀
  · obtain ⟨u,v,hu⟩ := P.mem_total.mp hx
    simpa only [← h₀,zero_mul] using H u v hu
  rw [← div_le_iff₀' h₀]
  exact P.le_K ht hx (fun u v hu => (div_le_iff₀' h₀).mpr (H u v hu))

theorem Transfers.K_max (h : Transfers P Q a b x y) (hx : x ∈ P.total)
    (ha : 0 ≤ a) (hr : 0 < r) : Q.K r y ≤ max a b * P.K r x :=
  (h.mono (le_max_left a b) (le_max_right a b)).K_scale hx
    (ha.trans (le_max_left _ _)) hr hr (mul_comm _ _)

end Curvature.Interpolation.Pair
