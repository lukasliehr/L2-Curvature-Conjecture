import Curvature.Harmonic.Finish.Product.Sobolev

/-!
# Triangle inequality for the square sum of the three ordered norms

For `st:fd019-3:finish-chart`, the coefficient of the linear source
must stay equal to one. Use the actual Euclidean norm of the three
nonnegative L² sizes before estimating the nonlinear term.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Harmonic.Finish

open Extension.Ball.Density

private def triple (a b c : ℝ) : X := WithLp.toLp 2 ![a,b,c]

private theorem triple_sq (a b c : ℝ) : ‖triple a b c‖ ^ 2 = a^2 + b^2 + c^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rfl

private theorem triple_le {a b c a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h₁ : a ≤ a₁+a₂) (h₂ : b ≤ b₁+b₂) (h₃ : c ≤ c₁+c₂) :
    ‖triple a b c‖ ≤ ‖triple a₁ b₁ c₁‖ + ‖triple a₂ b₂ c₂‖ := by
  refine le_trans ?_ (norm_add_le _ _)
  have he : triple a₁ b₁ c₁ + triple a₂ b₂ c₂ = triple (a₁+a₂) (b₁+b₂) (c₁+c₂) := by
    ext i
    fin_cases i <;> rfl
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [he, triple_sq, triple_sq]
  exact add_le_add (add_le_add (pow_le_pow_left₀ ha h₁ _) (pow_le_pow_left₀ hb h₂ _))
    (pow_le_pow_left₀ hc h₃ _)

private theorem local_triangle {V : Type*} [NormedAddCommGroup V] {f g : X → V}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (eLpNorm (f + g) 2 volume).toReal ≤
      (eLpNorm f 2 volume).toReal + (eLpNorm g 2 volume).toReal := by
  rw [← ENNReal.toReal_add hf.2.ne hg.2.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.2.ne,hg.2.ne⟩)
    (eLpNorm_add_le hf.1 hg.1 (by norm_num))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : X → E}

private theorem triple_size (hs : ContDiff ℝ ∞ f) (hf : h2 univ f < ⊤) :
    (h2 univ f).toReal =
      ‖triple (eLpNorm f 2 volume).toReal (eLpNorm (D₁ f) 2 volume).toReal
        (eLpNorm (D₂ f) 2 volume).toReal‖ := by
  have he := h2_toReal_eq_Q (h2_ordered_data hs hf)
  apply (sq_eq_sq₀ ENNReal.toReal_nonneg (norm_nonneg _)).mp
  rw [triple_sq]
  change (h2 (↑(⊤ : Sobolev.Ball.Region)) f).toReal ^ 2 = _
  rw [he]
  simp only [Sobolev.Ball.Q, Sobolev.Ball.size, if_pos (by decide : 1 ≤ 2), if_pos le_rfl,
    TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
  exact Real.sq_sqrt (by positivity)

theorem h2_add_le (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hk : HasCompactSupport f) (hl : HasCompactSupport g) :
    h2 univ (f+g) ≤ h2 univ f + h2 univ g := by
  have hu := h2_compact hf hk
  have hv := h2_compact hg hl
  have hs : ContDiff ℝ ∞ (f+g) := hf.add hg
  have hw := h2_compact hs (hk.add hl)
  have h₁ : D₁ (f+g) = D₁ f + D₁ g := by
    funext x
    rw [D₁,fderiv_add (df hf.contDiffAt) (df hg.contDiffAt)]
    rfl
  have h₂ : D₂ (f+g) = D₂ f + D₂ g := by
    have he : fderiv ℝ (f+g) = fderiv ℝ f + fderiv ℝ g :=
      funext fun _ => fderiv_add (df hf.contDiffAt) (df hg.contDiffAt)
    funext x
    rw [D₂,he,fderiv_add (df' hf.contDiffAt) (df' hg.contDiffAt)]
    rfl
  rw [← ENNReal.toReal_le_toReal hw.ne (ENNReal.add_ne_top.mpr ⟨hu.ne,hv.ne⟩),
    ENNReal.toReal_add hu.ne hv.ne, triple_size hs hw, triple_size hf hu, triple_size hg hv, h₁, h₂]
  exact triple_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (local_triangle (hf.continuous.memLp_of_hasCompactSupport hk)
      (hg.continuous.memLp_of_hasCompactSupport hl))
    (local_triangle ((D₁_continuous hf).memLp_of_hasCompactSupport (D₁_compact hk))
      ((D₁_continuous hg).memLp_of_hasCompactSupport (D₁_compact hl)))
    (local_triangle ((D₂_continuous hf).memLp_of_hasCompactSupport (D₂_compact hk))
      ((D₂_continuous hg).memLp_of_hasCompactSupport (D₂_compact hl)))

end Curvature.Harmonic.Finish
