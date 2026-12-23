import Curvature.NormalRecord.Potential
import Curvature.ProductSlab.Atoms.NullForm.Slab

/-!
# The quantities with derivatives of the smooth potential

For `st:fd180-2:forcing`. Integration by parts on the open slab shows that the classical frame
derivatives of a smooth function represent its weak ones. The representatives in (B6), (B7) and
(B12) are unique almost everywhere, so with the smooth potential of the normal record these
quantities are the norms of the classical arrays over the prefix.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Strategy.Slab

open Label

local notation "S₃" => 𝓘(ℝ,Harmonic.X)
local notation "A₄" => 𝓡∂ 4

universe u
variable {S : Slab.{u}}

/-- The frame derivatives have no boundary terms against compact tests of the open slab. -/
theorem integral_adj {f v : S.M → ℝ} (hf : SmoothScalar A₄ f) (hv : S.Test S.τ v) (μ : Fin 4) :
    ∫ p, S.d μ f p * v p ∂S.dM = ∫ p, f p * S.adj μ v p ∂S.dM := by
  have hY : Coarea.IsC1Field A₄ (S.e μ) := (S.smooth μ).c1
  let F : S.M → ℂ := fun p => (f p : ℂ)
  let w : S.M → ℂ := fun p => (v p : ℂ)
  have hF : Coarea.IsC1Map A₄ F := hf.map.linear Complex.ofRealCLM
  have hw : Coarea.IsC1Map A₄ w := hv.smooth.map.linear Complex.ofRealCLM
  have hs : tsupport w ⊆ tsupport v := closure_mono fun p hp hz => hp (by simp only [w,hz]; rfl)
  have hd (p : S.M) : mvfderiv A₄ w p (S.e μ p) = ((mvfderiv A₄ v p (S.e μ p) : ℝ) : ℂ) :=
    hv.smooth.map.linear_deriv Complex.ofRealCLM p _
  have hD (p : S.M) : mvfderiv A₄ F p (S.e μ p) = ((S.d μ f p : ℝ) : ℂ) :=
    hf.map.linear_deriv Complex.ofRealCLM p _
  have hK : IsCompact (tsupport F ∩ tsupport w ∩ S.t ⁻¹' Icc S.zero.val S.last.val) :=
    hv.compact.of_isClosed_subset (((isClosed_tsupport F).inter (isClosed_tsupport w)).inter
      (isClosed_Icc.preimage S.maximal.clock_smooth.continuous)) fun p hp => hs hp.1.2
  obtain ⟨i₁,i₂,-,he⟩ := S.maximal.slab.volume_parts S.maximal.atlas (t₁ := S.zero) (t₂ := S.last)
    S.positive (EuclideanSpace.basisFun (Fin 4) ℝ) (EuclideanSpace.basisFun (Fin 3) ℝ) hY hF hw
    hK
  have hz (r : S.J) (hr : (r:ℝ) ∉ Ioo 0 S.τ) (q : S.Leaf r) : w (S.j r q) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hq => hr ?_
    have hm : S.t (S.j r q) ∈ Ioo 0 S.τ := hv.support (hs hq)
    rwa [show S.t (S.j r q) = r from q.property] at hm
  have hcap (r : S.J) (hr : (r:ℝ) ∉ Ioo 0 S.τ) (G : S.Leaf r → ℂ) (ν : Measure (S.Leaf r)) :
      ∫ q, F (S.j r q) * w (S.j r q) * G q ∂ν = 0 := by
    refine (integral_congr_ae (g := fun _ => (0:ℂ)) (.of_forall fun q => ?_)).trans
      (integral_zero _ _)
    exact (congrArg (fun z => F (S.j r q) * z * G q) (hz r hr q)).trans (by rw [mul_zero,zero_mul])
  have hu : S.t ⁻¹' Icc S.zero.val S.last.val = univ := S.cut_last
  rw [hcap S.last (fun h => lt_irrefl _ h.2),hcap S.zero (fun h => lt_irrefl _ h.1),sub_self,
    add_zero,hu,Measure.restrict_univ] at he
  rw [hu,integrableOn_univ] at i₁ i₂
  have h₁ : LocallyIntegrable F S.dM :=
    locallyIntegrable_compact fun K hK => S.memLp_compact hF.continuous 1 hK
  have h₂ : LocallyIntegrable (fun p => mvfderiv A₄ F p (S.e μ p)) S.dM :=
    locallyIntegrable_compact fun K hK => S.memLp_compact (hF.continuous_along hY) 1 hK
  have j₁ := hv.integrable_complex h₂
  have j₂ := (hv.adj μ).integrable_complex h₁
  have h : ∫ p, mvfderiv A₄ F p (S.e μ p) * (v p : ℂ) ∂S.dM =
      ∫ p, F p * ((S.adj μ v p : ℝ) : ℂ) ∂S.dM := by
    refine sub_eq_zero.mp ((integral_sub j₁ j₂).symm.trans ?_)
    refine (integral_congr_ae (.of_forall fun p => ?_)).trans
      ((integral_add i₂ i₁).trans ((congrArg (_ + ·) he).trans (add_neg_cancel _)))
    have hv' : S.adj μ v p = -(mvfderiv A₄ v p (S.e μ p) +
        v p * Coarea.divergence S.metric.toSmoothMetric (S.e μ) p) :=
      congrArg Neg.neg (Coarea.divergence_smul S.metric.toSmoothMetric hY hv.smooth.map p)
    change _ - F p * ((S.adj μ v p : ℝ) : ℂ) = w p * _ + F p * mvfderiv A₄ w p (S.e μ p)
    rw [hv',hd]
    push_cast
    ring
  have e₁ : ∫ p, mvfderiv A₄ F p (S.e μ p) * (v p : ℂ) ∂S.dM =
      ((∫ p, S.d μ f p * v p ∂S.dM : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (.of_forall fun p =>
      (congrArg (· * (v p : ℂ)) (hD p)).trans (Complex.ofReal_mul _ _).symm)
  have e₂ : ∫ p, F p * ((S.adj μ v p : ℝ) : ℂ) ∂S.dM =
      ((∫ p, f p * S.adj μ v p ∂S.dM : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (.of_forall fun p => (Complex.ofReal_mul _ _).symm)
  rw [e₁,e₂] at h
  exact Complex.ofReal_injective h

theorem smooth_locallyIntegrable {f : S.M → ℝ} (hf : SmoothScalar A₄ f) (O : Set S.M) :
    LocallyIntegrableOn f O S.dM := by
  have h : LocallyIntegrable (fun p => (f p : ℂ)) S.dM := locallyIntegrable_compact fun K hK =>
    S.memLp_compact (Complex.continuous_ofReal.comp hf.mdifferentiable.continuous) 1 hK
  refine LocallyIntegrable.locallyIntegrableOn (fun p => ?_) O
  obtain ⟨U,hU,hi⟩ := h p
  exact ⟨U,hU,hi.re⟩

/-- The classical first derivatives represent the weak ones. -/
theorem represents_d {f : S.M → ℝ} (hf : SmoothScalar A₄ f) (μ : Fin 4) :
    S.Represents S.τ [μ] f (S.d μ f) :=
  ⟨smooth_locallyIntegrable hf _,smooth_locallyIntegrable (d_smooth hf μ) _,
    fun _ hv => integral_adj hf hv μ⟩

/-- The classical second derivatives represent the weak ones, the outer derivative first. -/
theorem represents_dd {f : S.M → ℝ} (hf : SmoothScalar A₄ f) (μ ν : Fin 4) :
    S.Represents S.τ [μ,ν] f (S.d μ (S.d ν f)) :=
  ⟨smooth_locallyIntegrable hf _,smooth_locallyIntegrable (d_smooth (d_smooth hf ν) μ) _,
    fun _ hv => (integral_adj (d_smooth hf ν) hv μ).trans (integral_adj hf (hv.adj μ) ν)⟩

variable {B : Fin 3 × Pair → S.M → ℝ} (hB : S.SmoothPotential B)
include hB

theorem SmoothPotential.first : S.PotentialDerivative
    (fun k : Fin 3 × (Fin 3 × Pair) => [k.1.succ]) (fun k => k.2) (S.grad B) :=
  ⟨B,hB.potential,fun k => represents_d (hB.smooth k.2) k.1.succ⟩

theorem SmoothPotential.second : S.PotentialDerivative
    (fun k : Fin 3 × Fin 4 × (Fin 3 × Pair) => [k.1.succ,k.2.1]) (fun k => k.2.2)
    (S.grad (S.full B)) :=
  ⟨B,hB.potential,fun k => represents_dd (hB.smooth k.2.2) k.1.succ k.2.1⟩

variable (𝒯 : S.Convention) {s : ℝ} (h₀ : 0 < s) (hs : s ≤ S.τ)

/-- (B6) over the prefix, with the classical derivatives of the smooth potential. -/
theorem SmoothPotential.Φ_b6 :
    S.Φ 𝒯 b6 h₀ hs = S.total s (S.len (S.contract (S.grad (S.full B)))) := by
  refine (quantity_b6 _ (NormalRecord.restrict_potential hB h₀ hs).second).trans ?_
  refine S.prefix_total h₀ hs fun a => ?_
  rw [← S.restrict_contract h₀ hs]
  refine congrArg (fun G => (S.restrict h₀ hs).contract G a) (funext fun k => ?_)
  exact S.prefix_grad h₀ hs (S.prefix_full h₀ hs (fun _ => rfl) hB.smooth) (full_smooth hB.smooth) k

/-- (B7) over the prefix, with the classical derivatives of the smooth potential. -/
theorem SmoothPotential.Φ_b7 :
    S.Φ 𝒯 b7 h₀ hs = S.total s (S.len (S.contractR (S.grad B))) := by
  refine (quantity_b7 _ (NormalRecord.restrict_potential hB h₀ hs).first).trans ?_
  refine S.prefix_total h₀ hs fun a => ?_
  rw [← S.restrict_contractR h₀ hs]
  refine congrArg (fun G => (S.restrict h₀ hs).contractR G a) (funext fun k => ?_)
  exact S.prefix_grad h₀ hs (fun _ => rfl) hB.smooth k

/-- (B12) over the prefix, with the classical derivatives of the smooth potential. -/
theorem SmoothPotential.Φ_b12 :
    S.Φ 𝒯 b12 h₀ hs = S.mixed (Ioo 0 s) 2 7 (S.len (S.grad B)) := by
  refine (quantity_b12 _ (NormalRecord.restrict_potential hB h₀ hs).first).trans ?_
  exact S.prefix_mixed h₀ hs (S.prefix_grad h₀ hs (fun _ => rfl) hB.smooth) 2 7

end Curvature.Strategy.Slab
