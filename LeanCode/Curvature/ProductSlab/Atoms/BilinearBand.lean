import Curvature.ProductSlab.Atoms.Annular
import Curvature.ProductSlab.Atoms.NullForm.Divergence

/-!
# Two bands in the gradient dual

Lemma `st:fd163-1:bilinear-band`. For `p ≤ q` the divergence lemma is applied to `a = e_kF_p` and
`c = e_lF'_q`, where `|da| ≤ |d²F_p|` and `|c| ≤ |dF'_q|`. With `m(p) = max(p/2,p/4)` the annular
bounds are `K2^(m(p))` and `K2^(-m(q))`, and `m(q) - m(p) ≥ (q - p)/4`. For `q < p` the two fields
are exchanged, which changes the sign of the null form.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space)
open Angular.Frequency (Sign)
open Wave (Point)
open Wave.Normal

variable {S : ℝ} {P : Product S}

/-- The array `d(e_kv)` consists of entries of `d²v`. -/
theorem Product.grad_d_le (P : Product S) (v : Point 3 → ℂ) (k : Fin 3) (p : Point 3) :
    ‖P.grad (P.d k v) p‖ ≤ ‖P.grad₂ v p‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun i _ => Finset.single_le_sum
    (f := fun j => ‖P.grad₂ v p (i,j)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)

/-- An entry of `dv` is at most its length. -/
theorem Product.d_le_grad (P : Product S) (v : Point 3 → ℂ) (l : Fin 3) (p : Point 3) :
    ‖P.d l v p‖ ≤ ‖P.grad v p‖ := PiLp.norm_apply_le (P.grad v p) l

/-- The exponent of one band in the norm of the second derivatives. -/
def bandExponent (p : ℤ) : ℝ := max ((p:ℝ) / 2) (p / 4)

theorem bandExponent_sub {p q : ℤ} (h : p ≤ q) :
    bandExponent p - bandExponent q ≤ -|(p:ℝ) - q| / 4 := by
  have h' : (p:ℝ) ≤ q := by exact_mod_cast h
  rw [abs_of_nonpos (sub_nonpos.mpr h'),bandExponent,bandExponent]
  rcases le_total 0 (p:ℝ) with hp | hp
  · rw [max_eq_left (by linarith),max_eq_left (by linarith)]
    linarith
  · rw [max_eq_right (by linarith)]
    have := le_max_right ((q:ℝ) / 2) (q / 4)
    linarith

section Bands

variable {K : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [TopologicalSpace.SeparableSpace X] (D : AtomData P K X) (R : Convention)

/-- The two annular bounds in one form for all bands. -/
theorem band_four (σ : Sign) (p : ℤ) {f : Space → ℂ} (h : MemLp (weighted f) 2 volume) :
    eLpNorm (P.grad (P.band D.ψ R σ f p)) 4 P.vol ≤
        ENNReal.ofReal (K * 2 ^ (-bandExponent p)) * D.ψ.mass f p ∧
      eLpNorm (P.grad₂ (P.band D.ψ R σ f p)) 4 P.vol ≤
        ENNReal.ofReal (K * 2 ^ bandExponent p) * D.ψ.mass f p := by
  obtain ⟨-,-,-,h₁,h₂⟩ := annular_bands D R σ p h
  rcases lt_or_ge p 0 with hp | hp
  · have hp' : (p:ℝ) < 0 := by exact_mod_cast hp
    rw [bandExponent,max_eq_right (by linarith),← neg_div]
    exact ⟨(h₂ hp).1,(h₂ hp).2.1⟩
  · have hp' : (0:ℝ) ≤ p := by exact_mod_cast hp
    rw [bandExponent,max_eq_left (by linarith),← neg_div]
    exact h₁ hp

/-- The case `p ≤ q`. -/
theorem bilinear_ordered (σ σ' : Sign) {p q : ℤ} (hpq : p ≤ q) {f f' : Space → ℂ}
    (h : MemLp (weighted f) 2 volume) (h' : MemLp (weighted f') 2 volume) (k l : Fin 3) :
    ∃ H : ℝ → ℝ, Measurable H ∧ (∀ t, 0 ≤ H t) ∧
      eLpNorm H 2 (volume.restrict (Icc 0 S)) ≤
        ENNReal.ofReal (16 * K ^ 4 * 2 ^ (-|(p:ℝ) - q| / 4)) * D.ψ.mass f p * D.ψ.mass f' q ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 S), ∀ i j : Fin 3, ∀ v : Space → ℂ, ContDiff ℝ ∞ v →
        HasCompactSupport v →
        ‖∫ x, nullForm (fun m => P.d m (P.d k (P.band D.ψ R σ f p)))
            (fun m => P.d m (P.d l (P.band D.ψ R σ' f' q))) i j (t,x) * v x ∂P.μ t‖ₑ ≤
          ENNReal.ofReal (H t) * P.sliceNorm 2 (P.grad fun p => v p.2) t := by
  obtain ⟨hF,-,hF₂,-⟩ := annular_bands D R σ p h
  obtain ⟨hG,hG₁,-⟩ := annular_bands D R σ' q h'
  have hK : 0 ≤ K := zero_le_one.trans D.one_le
  have ha := P.d_smooth hF k
  have hc := P.d_smooth hG l
  have ha₄ : MemLp (P.grad (P.d k (P.band D.ψ R σ f p))) 4 P.vol :=
    hF₂.mono (P.measurable_on (P.grad_smooth ha).continuousOn Subset.rfl)
      (.of_forall fun z => P.grad_d_le _ k z)
  have hc₄ : MemLp (P.d l (P.band D.ψ R σ' f' q)) 4 P.vol :=
    hG₁.mono (P.measurable_on hc.continuousOn Subset.rfl) (.of_forall fun z => P.d_le_grad _ l z)
  obtain ⟨H,hm,h₀,hn,hH⟩ := null_divergence D ha hc ha₄ hc₄
  refine ⟨H,hm,h₀,hn.trans ?_,hH⟩
  have h₁ := (eLpNorm_mono (p := 4) (μ := P.vol) fun z =>
    P.grad_d_le (P.band D.ψ R σ f p) k z).trans (band_four D R σ p h).2
  have h₂ := (eLpNorm_mono (p := 4) (μ := P.vol) fun z =>
    P.d_le_grad (P.band D.ψ R σ' f' q) l z).trans (band_four D R σ' q h').1
  refine (mul_le_mul' (mul_le_mul_right h₁ _) h₂).trans ?_
  have hx : 0 ≤ K * 2 ^ bandExponent p := mul_nonneg hK (Real.rpow_nonneg zero_le_two _)
  have hy : 0 ≤ 16 * K ^ 2 := by positivity
  have he : ENNReal.ofReal (16 * K ^ 2) * (ENNReal.ofReal (K * 2 ^ bandExponent p) *
      D.ψ.mass f p) * (ENNReal.ofReal (K * 2 ^ (-bandExponent q)) * D.ψ.mass f' q) =
      ENNReal.ofReal (16 * K ^ 2 * (K * 2 ^ bandExponent p) * (K * 2 ^ (-bandExponent q))) *
        D.ψ.mass f p * D.ψ.mass f' q := by
    rw [ENNReal.ofReal_mul (mul_nonneg hy hx),ENNReal.ofReal_mul hy]
    ring
  rw [he]
  refine mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) _
  calc 16 * K ^ 2 * (K * 2 ^ bandExponent p) * (K * 2 ^ (-bandExponent q)) =
        16 * K ^ 4 * 2 ^ (bandExponent p - bandExponent q) := by
        rw [sub_eq_add_neg,Real.rpow_add zero_lt_two]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two
        (bandExponent_sub hpq)) (by positivity)

/-- **Lemma** `st:fd163-1:bilinear-band`. The null form of `e_kF_p` and `e_lF'_q` in the dual of the
gradient norm, with one majorant for all i, j and all tests at almost every time. -/
theorem bilinear_band (σ σ' : Sign) (p q : ℤ) {f f' : Space → ℂ}
    (h : MemLp (weighted f) 2 volume) (h' : MemLp (weighted f') 2 volume) (k l : Fin 3) :
    ∃ H : ℝ → ℝ, Measurable H ∧ (∀ t, 0 ≤ H t) ∧
      eLpNorm H 2 (volume.restrict (Icc 0 S)) ≤
        ENNReal.ofReal (16 * K ^ 4 * 2 ^ (-|(p:ℝ) - q| / 4)) * D.ψ.mass f p * D.ψ.mass f' q ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 S), ∀ i j : Fin 3, ∀ v : Space → ℂ, ContDiff ℝ ∞ v →
        HasCompactSupport v →
        ‖∫ x, nullForm (fun m => P.d m (P.d k (P.band D.ψ R σ f p)))
            (fun m => P.d m (P.d l (P.band D.ψ R σ' f' q))) i j (t,x) * v x ∂P.μ t‖ₑ ≤
          ENNReal.ofReal (H t) * P.sliceNorm 2 (P.grad fun p => v p.2) t := by
  rcases le_total p q with hpq | hpq
  · exact bilinear_ordered D R σ σ' hpq h h' k l
  · obtain ⟨H,hm,h₀,hn,hH⟩ := bilinear_ordered D R σ' σ hpq h' h l k
    refine ⟨H,hm,h₀,hn.trans_eq ?_,?_⟩
    · rw [abs_sub_comm (q:ℝ),mul_right_comm]
    · filter_upwards [hH] with t ht i j v hv hs
      refine le_of_eq_of_le ?_ (ht i j v hv hs)
      rw [← enorm_neg,← integral_neg]
      refine congrArg _ (integral_congr_ae (.of_forall fun x => ?_))
      simp only [nullForm]
      ring

end Bands

end Curvature.ProductSlab.FixedPhase
